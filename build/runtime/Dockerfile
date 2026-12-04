FROM ubuntu:26.04 AS compiler
# The CodeBuild worker returns ENOSYS when Resolute tar extracts nested paths.
# Use Noble's GNU tar in the compiler stage for archive compatibility.
COPY --from=ubuntu:24.04 /usr/bin/tar /usr/local/bin/tar
ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends sudo git ca-certificates curl lld clang build-essential && \
    useradd -m -s /bin/bash builder && echo 'builder ALL=(ALL) NOPASSWD: ALL' > /etc/sudoers.d/builder
RUN install -d -o builder -g builder /src
WORKDIR /src
COPY --chown=builder:builder . /src/
USER builder
ENV HHVM_OSS_C_COMPILER=clang HHVM_OSS_CXX_COMPILER=clang++ HHVM_OSS_JOBS=6
RUN build/oss_build.sh
RUN build/runtime/package-files "$HOME/hhvm-oss/hhvm/hphp/hhvm/hhvm" /tmp/runtime

FROM ubuntu:26.04
ARG REVISION
LABEL org.opencontainers.image.source="https://github.com/muglug/hhvm" org.opencontainers.image.revision=$REVISION
RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends ca-certificates tzdata && rm -rf /var/lib/apt/lists/*
COPY --from=compiler /tmp/runtime/lib/ /opt/hhvm/lib/
COPY --from=compiler /tmp/runtime/hhvm /usr/local/bin/hhvm
RUN echo /opt/hhvm/lib > /etc/ld.so.conf.d/flags-hhvm.conf && ldconfig && hhvm --version
