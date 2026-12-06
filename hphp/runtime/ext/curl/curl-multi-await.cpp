#include "hphp/runtime/ext/curl/curl-multi-await.h"

#include "hphp/runtime/ext/curl/curl-resource.h"
#include "hphp/runtime/ext/asio/socket-event.h"

#include "hphp/util/compatibility.h"

namespace HPHP {
/////////////////////////////////////////////////////////////////////////////
// CurlEventHandler

struct CurlEventHandler : AsioEventHandler {
  CurlEventHandler(int fd, int events, CurlMultiAwait* cma):
    m_curlMultiAwait(cma),
    m_fd(fd),
    m_events(events) {}

  bool start(AsioEventBase* base) {
    initHandler(base, folly::NetworkSocket::fromFd(m_fd));
    return registerHandler(m_events);
  }

  void handlerReady(uint16_t /*events*/) noexcept override {
    m_curlMultiAwait->setFinished(m_fd);
  }

  TYPE_SCAN_IGNORE_BASES(folly::EventHandler);

 private:
  CurlMultiAwait* m_curlMultiAwait;
  int m_fd;
  int m_events;
};

/////////////////////////////////////////////////////////////////////////////
// CurlTimeoutHandler

struct CurlTimeoutHandler : AsioTimeoutHandler {
  explicit CurlTimeoutHandler(CurlMultiAwait* cma): m_curlMultiAwait(cma) {}

  void timeoutExpired() noexcept override {
    m_curlMultiAwait->setFinished(-1);
  }

  TYPE_SCAN_IGNORE_BASES(folly::AsyncTimeout);
 private:
  CurlMultiAwait* m_curlMultiAwait;
};

/////////////////////////////////////////////////////////////////////////////
// CurlMultiAwait

CurlMultiAwait::CurlMultiAwait(req::ptr<CurlMultiResource> multi,
                               double timeout) {
  addLowHandles(multi);
  addHighHandles(multi);
  if (m_handlers.empty()) {
    markAsFinished();
    return;
  }

  int64_t timeout_ms = timeout * 1000;
  if (timeout_ms > 0) {
    m_timeout = std::make_unique<CurlTimeoutHandler>(this);
  }

  auto const base = getSingleton<AsioEventBase>();
  base->runInEventBaseThreadAndWait([&] {
    bool registered = false;
    for (auto const& handler : m_handlers) {
      if (handler->start(base.get())) registered = true;
    }
    if (!registered) return setFinished(-1);
    if (m_timeout) {
      m_timeout->attachEventBase(base.get());
      m_timeout->scheduleTimeout(timeout_ms);
    }
  });
}

CurlMultiAwait::~CurlMultiAwait() {
  // setFinished() has normally disarmed everything already.  If the event is
  // destroyed without finishing, the callbacks still belong to the event-base
  // thread and have to be torn down there.
  if (m_handlers.empty() && !m_timeout) return;
  // Without an event base there is nothing left to unregister from.
  if (auto const base = getSingleton<AsioEventBase>()) {
    base->runInEventBaseThreadAndWait([this] {
      m_handlers.clear();
      m_timeout.reset();
    });
  }
}

void CurlMultiAwait::unserialize(TypedValue& c) {
  c.m_type = KindOfInt64;
  c.m_data.num = m_result;
}

void CurlMultiAwait::setFinished(int fd) {
  // On the event-base thread, disarm every callback before handing the event
  // to Asio. markAsFinished() can destroy this immediately after cancellation.
  m_handlers.clear();
  m_timeout.reset();
  m_result = fd;
  markAsFinished();
}

void CurlMultiAwait::addHandle(int fd, int events) {
  m_handlers.push_back(std::make_unique<CurlEventHandler>(fd, events, this));
}

// Ask curl_multi for its handles directly
// This is preferable as we get to know which
// are blocking on reads, and which on writes.
void CurlMultiAwait::addLowHandles(req::ptr<CurlMultiResource> multi) {
  fd_set read_fds, write_fds;
  int max_fd = -1;
  FD_ZERO(&read_fds); FD_ZERO(&write_fds);
  if ((CURLM_OK != curl_multi_fdset(multi->get(), &read_fds, &write_fds,
                                    nullptr, &max_fd)) ||
      (max_fd < 0)) {
    return;
  }
  for (int i = 0 ; i <= max_fd; ++i) {
    int events = 0;
    if (FD_ISSET(i, &read_fds))  events |= AsioEventHandler::READ;
    if (FD_ISSET(i, &write_fds)) events |= AsioEventHandler::WRITE;
    if (events) {
      addHandle(i, events);
    }
  }
}

// Check for file descriptors >= FD_SETSIZE
// which can't be returned in an fdset
// This is a little hacky, but necessary given cURL's APIs
void CurlMultiAwait::addHighHandles(req::ptr<CurlMultiResource> multi) {
  for (auto const& ch : multi->getEasyHandles()) {
    long sock;
    auto const code = curl_easy_getinfo(ch->get(), CURLINFO_LASTSOCKET, &sock);
    if ((code != CURLE_OK) || (sock < FD_SETSIZE)) {
      continue;
    }
    // No idea which type of event it needs, ask for everything
    addHandle(sock, AsioEventHandler::READ_WRITE);
  }
}


/////////////////////////////////////////////////////////////////////////////
}
