#pragma once

#include <memory>
#include <vector>

#include "hphp/runtime/ext/asio/asio-external-thread-event.h"
#include "hphp/runtime/ext/curl/curl-multi-resource.h"

namespace HPHP {
/////////////////////////////////////////////////////////////////////////////

struct CurlEventHandler;
struct CurlTimeoutHandler;

struct CurlMultiAwait : AsioExternalThreadEvent {
  CurlMultiAwait(req::ptr<CurlMultiResource> multi, double timeout);
  ~CurlMultiAwait() override;

  void unserialize(TypedValue& c) override;

 private:
  friend struct CurlEventHandler;
  friend struct CurlTimeoutHandler;
  void setFinished(int fd);

  void addHandle(int fd, int events);
  void addLowHandles(req::ptr<CurlMultiResource> multi);
  void addHighHandles(req::ptr<CurlMultiResource> multi);

  std::unique_ptr<CurlTimeoutHandler> m_timeout;
  std::vector<std::unique_ptr<CurlEventHandler>> m_handlers;
  int m_result{-1};
};

/////////////////////////////////////////////////////////////////////////////
}
