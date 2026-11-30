# Lean Verify: the image in which solana-verify builds a Lean program from its repository (lean-verify).
# Published as ghcr.io/midtermdev/lean-verify:<Lean version> by .github/workflows/verify-image.yml.
ARG LEAN_VERSION=4.36.0
ARG LEAN_SHA256=2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb

FROM debian:bookworm-slim@sha256:e67eeead736ff7bbe258ef088bff683635c561b1fcfefad0806c1df4ab49ce0e AS lean
ARG LEAN_VERSION
ARG LEAN_SHA256
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl zstd \
 && curl -fsSL -o /lean.tar.zst https://github.com/leanprover/lean4/releases/download/v$LEAN_VERSION/lean-$LEAN_VERSION-linux.tar.zst \
 && echo "$LEAN_SHA256  /lean.tar.zst" | sha256sum -c - \
 && mkdir -p /opt/lean && tar --zstd -xf /lean.tar.zst -C /opt/lean --strip-components=1 && rm /lean.tar.zst

FROM debian:bookworm-slim@sha256:e67eeead736ff7bbe258ef088bff683635c561b1fcfefad0806c1df4ab49ce0e
ARG LEAN_VERSION
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git jq make \
 && rm -rf /var/lib/apt/lists/* && git config --system safe.directory '*'
COPY --from=lean /opt/lean /opt/lean
COPY lean-verify /usr/local/bin/
RUN ln -s lean-verify /usr/local/bin/cargo && ln -s lean-verify /usr/local/bin/rustup
ENV PATH=/opt/lean/bin:$PATH LEAN_VERSION=$LEAN_VERSION HOME=/tmp
LABEL org.opencontainers.image.source=https://github.com/MidTermDev/lean-Solana-client
LABEL org.opencontainers.image.description="Lean Verify: verified builds of Solana programs written in Lean"
WORKDIR /build
ENTRYPOINT ["lean-verify"]
