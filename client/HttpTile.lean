import Layout
import Export
import Net.Http

/-!
# http

An optional tile that answers HTTP on a socket the supervisor opened:

    GET /summary.json   totals and breakdowns
    GET /nodes.json     the same plus every node
    GET /metrics        Prometheus text format
    GET /programs.json  where the executor's time goes, by program (`STATE/replay/programs.json`)
    GET /               a short index

One connection at a time, one request per connection. It reads the shared
pages like the dashboard does; the gossip and verify tiles never know it
exists.
-/

def httpIndex : String :=
  "lean-solana-client\n\n" ++
  "  /summary.json   totals and the client/version breakdown\n" ++
  "  /nodes.json     the same, plus every node seen in gossip\n" ++
  "  /metrics        Prometheus metrics\n" ++
  "  /programs.json  where the executor (leansol replay --live) spends its time, by program\n"

def httpTile (sh : Shared) (cfg : Config) : IO Unit := do
  -- (one request at a time; the largest answer is the list of every node)
  Tile.arena "http" 128
  Tile.lock "http"
  let text := "text/plain; charset=utf-8"
  repeat
    let conn ← Sys.accept sh.httpFd
    if Sys.isErr conn then
      IO.sleep 10
      continue
    -- never let one slow client hold the endpoint
    Sys.setTimeout conn 20 2000
    Sys.setTimeout conn 21 5000
    let path := Http.requestPath (← Sys.read conn 4096)
    let mut resp := Http.response "404 Not Found" text 0 "not found\n".toUTF8
    if Http.isPath path "/summary.json" then
      resp := Http.response "200 OK" "application/json" 2 (← Export.json sh cfg false).toUTF8
    else if Http.isPath path "/nodes.json" then
      resp := Http.response "200 OK" "application/json" 10 (← Export.json sh cfg true).toUTF8
    else if Http.isPath path "/metrics" then
      resp := Http.response "200 OK" "text/plain; version=0.0.4; charset=utf-8" 2 (← Export.prometheus sh cfg).toUTF8
    else if Http.isPath path "/programs.json" && cfg.stateDir != "" then
      let b ← Sys.readFile s!"{cfg.stateDir}/replay/programs.json" 0x100000
      if b.size != 0 then
        resp := Http.response "200 OK" "application/json" 60 b
    else if Http.isPath path "/" then
      resp := Http.response "200 OK" text 60 httpIndex.toUTF8
    else if path.size == 0 then
      resp := Http.response "400 Bad Request" text 0 "only GET is supported\n".toUTF8
    let _ ← Sys.sendAll conn resp
    Sys.close conn
