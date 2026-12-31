#!/usr/bin/env python3
"""
Chess Arena - browser GUI for your C++ chess engine.

  python3 chess_gui.py            (Windows: py chess_gui.py)

Keep this file next to chess_fixed.cpp. On first run it compiles the engine
(needs g++), then opens http://localhost:8000 with a real board:
  * Play tab  : you vs the engine (board flips when you pick Black)
  * Arena tab : engine vs engine matches, watched live with a score table

Only the Python standard library is used. The server listens on 127.0.0.1 only.
"""
import json
import os
import re
import shutil
import subprocess
import sys
import threading
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "chess_fixed.cpp")
EXE = os.environ.get("CHESS_ENGINE") or os.path.join(
    HERE, "chess_engine" + (".exe" if os.name == "nt" else ""))
MOVE_RE = re.compile(r"^[a-h][1-8][a-h][1-8][qrbn]?$")


# ------------------------------------------------------------------ engine
def ensure_engine():
    if os.environ.get("CHESS_ENGINE"):
        return
    if os.path.exists(EXE):
        return
    if not os.path.exists(SRC):
        sys.exit("Cannot find chess_fixed.cpp next to this script.")
    cxx = shutil.which("g++") or shutil.which("clang++")
    if not cxx:
        sys.exit("No C++ compiler found. Compile it yourself:\n"
                 "  g++ -O2 -std=c++17 -o chess_engine chess_fixed.cpp\n"
                 "then run this script again.")
    print("Compiling engine...")
    r = subprocess.run([cxx, "-O2", "-std=c++17", "-o", EXE, SRC],
                       capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit("Compile failed:\n" + r.stderr)


def run_engine(script, timeout):
    p = subprocess.run([EXE, "uci"], input=script, capture_output=True,
                       text=True, timeout=timeout, cwd=HERE)
    return p.stdout.splitlines()


def position_cmd(moves):
    return "position startpos" + (" moves " + " ".join(moves) if moves else "")


def clean_moves(v):
    if not isinstance(v, list) or len(v) > 800:
        raise ValueError("bad move list")
    for m in v:
        if not isinstance(m, str) or not MOVE_RE.match(m):   # also blocks command injection
            raise ValueError("bad move: %r" % (m,))
    return v


def get_pos(moves):
    lines = run_engine(position_cmd(moves) + "\nlegal\nquit\n", 30)
    out = {"fen": None, "status": "ok", "checksq": "-", "legal": {}}
    for ln in lines:
        if ln.startswith("fen "):
            out["fen"] = ln[4:]
        elif ln.startswith("status "):
            out["status"] = ln[7:].strip()
        elif ln.startswith("checksq "):
            out["checksq"] = ln[8:].strip()
        elif ln.startswith("legal"):
            for tok in ln.split()[1:]:
                u, _, san = tok.partition(":")
                out["legal"][u] = san
    if not out["fen"]:
        raise RuntimeError("engine gave no position (is it built correctly?)")
    return out


def do_go(body):
    moves = clean_moves(body.get("moves", []))
    depth = max(0, min(64, int(body.get("depth") or 0)))
    movetime = max(0, min(60000, int(body.get("movetime") or 0)))
    if movetime == 0:
        movetime = 500 if depth == 0 else 10000
    learn = "true" if body.get("learn", True) else "false"
    go = "go" + (" depth %d" % depth if depth else "") + " movetime %d" % movetime
    script = "setoption name UseLearning value %s\n%s\n%s\nquit\n" % (
        learn, position_cmd(moves), go)
    lines = run_engine(script, movetime / 1000.0 + 60)

    best, info = None, None
    for ln in lines:
        if ln.startswith("bestmove"):
            parts = ln.split()
            best = parts[1] if len(parts) > 1 else None
        elif ln.startswith("info ") and " score " in ln:
            info = ln
    res = {"bestmove": best, "score": None, "depth": None, "nodes": None, "pos": None}
    if info:
        t = info.split()
        sign = 1 if len(moves) % 2 == 0 else -1      # engine score -> White's point of view
        if "depth" in t:
            res["depth"] = int(t[t.index("depth") + 1])
        if "nodes" in t:
            res["nodes"] = int(t[t.index("nodes") + 1])
        i = t.index("score")
        if t[i + 1] == "cp":
            res["score"] = {"cp": sign * int(t[i + 2])}
        elif t[i + 1] == "mate":
            res["score"] = {"mate": sign * int(t[i + 2])}
    if best and best != "0000" and MOVE_RE.match(best):
        res["pos"] = get_pos(moves + [best])
    return res


def engine_info():
    n = 0
    for ln in run_engine("uci\nquit\n", 10):
        m = re.search(r"learned_games (\d+)", ln)
        if m:
            n = int(m.group(1))
    return {"learned_games": n}


# ------------------------------------------------------------------ http
class Handler(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def _send(self, code, payload, ctype="application/json; charset=utf-8"):
        data = payload if isinstance(payload, bytes) else json.dumps(payload).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self):
        if self.path in ("/", "/index.html"):
            self._send(200, HTML.encode("utf-8"), "text/html; charset=utf-8")
        elif self.path == "/api/info":
            try:
                self._send(200, engine_info())
            except Exception as e:
                self._send(500, {"error": str(e)})
        else:
            self._send(404, {"error": "not found"})

    def do_POST(self):
        try:
            n = int(self.headers.get("Content-Length") or 0)
            body = json.loads(self.rfile.read(n) or b"{}")
            if self.path == "/api/pos":
                self._send(200, get_pos(clean_moves(body.get("moves", []))))
            elif self.path == "/api/go":
                self._send(200, do_go(body))
            else:
                self._send(404, {"error": "not found"})
        except (ValueError, TypeError) as e:
            self._send(400, {"error": str(e)})
        except subprocess.TimeoutExpired:
            self._send(500, {"error": "engine timed out"})
        except Exception as e:
            self._send(500, {"error": str(e)})


def main():
    ensure_engine()

    port = int(os.environ.get("PORT", "8000"))

    server = ThreadingHTTPServer(
        ("0.0.0.0", port),
        Handler
    )

    print("Chess Arena running on port", port)

    if not os.environ.get("NO_BROWSER"):
        url = "http://localhost:%d" % port
        threading.Timer(
            0.6,
            lambda: webbrowser.open(url)
        ).start()

    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nbye")


HTML = r'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Chess Arena</title>
<style>
  :root{
    --bg:#1b1a18; --panel:#262421; --panel2:#2e2b27; --line:#3b3732;
    --text:#ebe7e0; --muted:#a29c92; --accent:#8bb84f; --accent-d:#6e9a38; --warn:#e0a63a; --bad:#d4543f;
    --light:#f0d9b5; --dark:#b58863;
  }
  *{box-sizing:border-box}
  html,body{margin:0}
  body{background:var(--bg);color:var(--text);font:15px/1.45 system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;min-height:100vh}
  h1{font-size:18px;margin:0;letter-spacing:.3px}
  .top{max-width:1180px;margin:0 auto;padding:14px 16px 0;display:flex;align-items:center;gap:10px}
  .top .logo{font-size:26px;line-height:1}
  .top .sub{color:var(--muted);font-size:13px}

  .app{display:grid;grid-template-columns:auto minmax(320px,380px);gap:22px;max-width:1180px;margin:0 auto;padding:12px 16px 24px;align-items:start;justify-content:center}
  .stage{display:flex;gap:24px;--bs:clamp(280px,min(100vh - 190px,100vw - 520px),760px)}
  @media(max-width:920px){
    .app{grid-template-columns:1fr}
    .stage{--bs:min(100vw - 120px,640px);justify-content:center}
  }
  @media(max-width:600px){
    .stage{--bs:min(100vw - 98px,640px);gap:16px}
    .evalbar{width:22px}
    #evaltxt{font-size:8px}
  }

  /* eval bar */
  .evalbar{position:relative;width:32px;height:var(--bs);margin-top:36px;border-radius:5px;overflow:hidden;background:#403d39;flex:none;border:1px solid #000}
  #evalfill{position:absolute;left:0;right:0;background:#f4f1ea;transition:height .5s ease;height:50%}
  #evalfill.top{top:0}
  #evalfill.bot{bottom:0}
  #evaltxt{position:absolute;left:0;right:0;font-size:10px;letter-spacing:-.2px;white-space:nowrap;text-align:center;font-weight:700;color:#222;z-index:2}
  #evaltxt.lo{bottom:3px}
  #evaltxt.hi{top:3px;color:#ddd}

  .boardcol{width:var(--bs)}
  .player{display:flex;align-items:center;gap:9px;height:36px;padding:0 4px;font-weight:600}
  .player .dot{width:14px;height:14px;border-radius:50%;border:2px solid #777;flex:none}
  .player .dot.w{background:#fff}
  .player .dot.b{background:#222}
  .player .tag{margin-left:auto;font-weight:500;font-size:13px;color:var(--muted)}
  .player.turn .pname::after{content:" \25CF";color:var(--accent);font-size:11px;vertical-align:middle}

  .boardbox{position:relative;width:var(--bs);height:var(--bs);border-radius:6px;overflow:hidden;
    box-shadow:0 0 0 10px #5b3d27, 0 0 0 11px #2a1a0e, 0 14px 34px rgba(0,0,0,.55)}
  #board{display:block;width:100%;height:100%;touch-action:none;user-select:none;-webkit-user-select:none;cursor:default}
  #board .lt{fill:var(--light)}
  #board .dk{fill:var(--dark)}
  #board .hl{fill:rgba(255,226,60,.42)}
  #board .sel{fill:rgba(255,226,60,.62)}
  #board .coord{font:700 17px system-ui,sans-serif;pointer-events:none}
  #board .coord.onlt{fill:var(--dark)}
  #board .coord.ondk{fill:var(--light)}
  #board .pc{font-family:"Segoe UI Symbol","Noto Sans Symbols 2","Apple Symbols","DejaVu Sans","Arial Unicode MS",sans-serif;
    font-size:88px;text-anchor:middle;paint-order:stroke;stroke-linejoin:round;pointer-events:none}
  #board .pc.w{fill:#fff;stroke:#2b2b2b;stroke-width:5px}
  #board .pc.b{fill:#1f1f1f;stroke:rgba(255,255,255,.55);stroke-width:4px}
  #board .own{cursor:grab}
  .dot-hint{fill:rgba(20,20,20,.28);pointer-events:none}
  .ring-hint{fill:none;stroke:rgba(20,20,20,.3);stroke-width:9;pointer-events:none}

  #promo{position:absolute;inset:0;display:none;background:rgba(0,0,0,.35);z-index:5}
  #promo.on{display:block}
  #promo .stack{position:absolute;width:12.5%;display:flex;background:#fff;border-radius:6px;box-shadow:0 6px 22px rgba(0,0,0,.5);overflow:hidden}
  #promo .stack.down{flex-direction:column;top:0}
  #promo .stack.up{flex-direction:column-reverse;bottom:0}
  #promo button{aspect-ratio:1;border:0;background:#fff;font-size:calc(var(--bs) * .085);line-height:1;cursor:pointer;padding:0;color:#222;
    font-family:"Segoe UI Symbol","Noto Sans Symbols 2","Apple Symbols","DejaVu Sans",sans-serif}
  #promo button:hover{background:#dff0c4}

  /* right panel */
  .panel{background:var(--panel);border:1px solid var(--line);border-radius:10px;overflow:hidden}
  .tabs{display:flex;background:var(--panel2);border-bottom:1px solid var(--line)}
  .tabs button{flex:1;padding:11px 8px;background:none;border:0;color:var(--muted);font:600 14px inherit;font-family:inherit;cursor:pointer;border-bottom:3px solid transparent}
  .tabs button.on{color:var(--text);border-bottom-color:var(--accent)}
  .sec{padding:14px;display:none}
  .sec.on{display:block}
  label{display:block;font-size:12px;color:var(--muted);margin:0 0 4px;text-transform:uppercase;letter-spacing:.5px}
  select,input[type=number]{width:100%;padding:8px 9px;background:#1d1b19;color:var(--text);border:1px solid var(--line);border-radius:6px;font:inherit}
  .row{display:grid;grid-template-columns:1fr 1fr;gap:10px;margin-bottom:10px}
  .btns{display:flex;gap:8px;flex-wrap:wrap;margin-top:4px}
  button.btn{flex:1;min-width:80px;padding:9px 12px;border-radius:7px;border:1px solid var(--line);background:#383430;color:var(--text);font:600 14px inherit;font-family:inherit;cursor:pointer}
  button.btn:hover{background:#443f39}
  button.btn.primary{background:var(--accent-d);border-color:var(--accent-d);color:#fff}
  button.btn.primary:hover{background:var(--accent)}
  button.btn.danger{background:#7a3328;border-color:#7a3328}
  button.btn:disabled{opacity:.45;cursor:default}
  .check{display:flex;gap:7px;align-items:center;margin:8px 0 0;font-size:13px;color:var(--text);text-transform:none;letter-spacing:0}
  .cardAB{background:var(--panel2);border:1px solid var(--line);border-radius:8px;padding:10px;margin-bottom:10px}
  .cardAB h3{margin:0 0 8px;font-size:14px}
  .hint{font-size:12px;color:var(--muted);margin:6px 0 0}

  .score{display:flex;align-items:center;justify-content:center;gap:16px;margin:12px 0 8px;font-weight:800;font-size:26px}
  .score small{display:block;font-size:11px;font-weight:600;color:var(--muted);text-align:center}
  .score .mid{font-size:16px;color:var(--muted)}
  #gamesTable{width:100%;border-collapse:collapse;font-size:12.5px}
  #gamesTable td{padding:3px 4px;border-top:1px solid var(--line)}
  #gamesTable td:last-child{color:var(--muted)}

  .status{padding:12px 14px;border-top:1px solid var(--line);font-weight:600;min-height:46px;display:flex;align-items:center;gap:8px}
  .status.over{background:#2f3a21;color:#d9f0b4}
  .status.chk{color:var(--warn)}
  .status.err{color:#ff9b8a;background:#3a1f1a}
  .spin{width:14px;height:14px;border:2px solid var(--line);border-top-color:var(--accent);border-radius:50%;animation:sp .8s linear infinite;flex:none}
  @keyframes sp{to{transform:rotate(360deg)}}
  #moves{max-height:250px;overflow-y:auto;border-top:1px solid var(--line);padding:6px 10px;font-size:14px;font-variant-numeric:tabular-nums}
  #moves .mv{display:grid;grid-template-columns:34px 1fr 1fr;padding:2px 4px;border-radius:4px}
  #moves .mv:nth-child(even){background:rgba(255,255,255,.03)}
  #moves .n{color:var(--muted)}
  #moves .m.cur{background:var(--accent-d);color:#fff;border-radius:4px;padding:0 5px;margin-left:-5px;display:inline-block;width:fit-content}
  .mvfoot{padding:8px 10px;border-top:1px solid var(--line);display:flex;gap:8px}
  .empty{color:var(--muted);padding:8px 4px}
</style>
</head>
<body>
<div class="top">
  <span class="logo">&#9822;</span>
  <div><h1>Chess Arena</h1><div class="sub">Play your engine or watch engines fight</div></div>
</div>

<div class="app">
  <!-- LEFT: board -->
  <div class="stage">
    <div class="evalbar" title="Engine evaluation (White's point of view)">
      <div id="evalfill" class="bot"></div><span id="evaltxt" class="lo">0.0</span>
    </div>
    <div class="boardcol">
      <div class="player" id="topPlayer"><span class="dot b"></span><span class="pname">Engine</span><span class="tag"></span></div>
      <div class="boardbox" id="boardbox">
        <svg id="board" viewBox="0 0 800 800" xmlns="http://www.w3.org/2000/svg"></svg>
        <div id="promo"></div>
      </div>
      <div class="player" id="botPlayer"><span class="dot w"></span><span class="pname">You</span><span class="tag"></span></div>
    </div>
  </div>

  <!-- RIGHT: controls -->
  <div>
    <div class="panel">
      <div class="tabs">
        <button class="on" data-tab="play">Play</button>
        <button data-tab="arena">Arena</button>
      </div>

      <div class="sec on" id="tab-play">
        <div class="row">
          <div><label for="side">Play as</label>
            <select id="side"><option value="w">White</option><option value="b">Black</option><option value="r">Random</option></select></div>
          <div><label for="level">Engine level</label><select id="level"></select></div>
        </div>
        <div class="btns">
          <button class="btn primary" id="btnNew">New game</button>
          <button class="btn" id="btnUndo">Undo</button>
          <button class="btn" id="btnFlip">Flip</button>
        </div>
        <p class="hint">Click a piece then a square, or drag it. The board turns to Black's side when you play Black.</p>
      </div>

      <div class="sec" id="tab-arena">
        <div class="cardAB">
          <h3>Engine A</h3>
          <div class="row" style="margin:0">
            <div><label for="lvA">Level</label><select id="lvA"></select></div>
            <div><label>&nbsp;</label><label class="check"><input type="checkbox" id="lnA" checked> Learned eval</label></div>
          </div>
        </div>
        <div class="cardAB">
          <h3>Engine B</h3>
          <div class="row" style="margin:0">
            <div><label for="lvB">Level</label><select id="lvB"></select></div>
            <div><label>&nbsp;</label><label class="check"><input type="checkbox" id="lnB" checked> Learned eval</label></div>
          </div>
        </div>
        <div class="row">
          <div><label for="nGames">Games</label><input type="number" id="nGames" min="1" max="200" value="6"></div>
          <div><label for="rndPlies">Random opening</label>
            <select id="rndPlies"><option value="0">None</option><option value="2">2 plies</option><option value="4" selected>4 plies</option><option value="6">6 plies</option></select></div>
        </div>
        <div class="row">
          <div><label for="delay">Move delay</label>
            <select id="delay"><option value="0">Fastest</option><option value="300" selected>0.3 s</option><option value="800">0.8 s</option><option value="1500">1.5 s</option></select></div>
          <div></div>
        </div>
        <div class="btns">
          <button class="btn primary" id="btnArena">Start arena</button>
          <button class="btn danger" id="btnArenaStop" disabled>Stop</button>
        </div>
        <p class="hint" id="learnNote"></p>
        <div class="score">
          <div><span id="sA">0</span><small id="nameA">A</small></div>
          <div class="mid"><span id="sD">0</span><small>draws</small></div>
          <div><span id="sB">0</span><small id="nameB">B</small></div>
        </div>
        <table id="gamesTable"><tbody></tbody></table>
      </div>

      <div class="status" id="status"></div>
      <div id="moves"></div>
      <div class="mvfoot"><button class="btn" id="btnPgn">Copy moves</button></div>
    </div>
  </div>
</div>

<script>
(() => {
'use strict';
const $ = s => document.querySelector(s);
const START = 'rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1';
const GLYPH = {K:'\u265A', Q:'\u265B', R:'\u265C', B:'\u265D', N:'\u265E', P:'\u265F\uFE0E'};
const LEVELS = [
  {n:'Beginner', d:1, t:50},
  {n:'Easy',     d:2, t:100},
  {n:'Casual',   d:3, t:300},
  {n:'Club',     d:5, t:700},
  {n:'Strong',   d:8, t:1500},
  {n:'Maximum',  d:0, t:3000},
];
const OVER = ['mate','stalemate','fifty','repetition','material'];
const svg = $('#board');

let mode = 'play', human = 'w', flip = false, busy = false, gameId = 0;
let G = {moves:[], sans:[], last:null, pos:null};
let cur = {board:null, stm:'w'};
let sel = null, drag = null, promoCtx = null;
const sleep = ms => new Promise(r => setTimeout(r, ms));

/* ---------- API ---------- */
async function api(path, body){
  const r = await fetch(path, body === undefined ? {} :
    {method:'POST', headers:{'Content-Type':'application/json'}, body:JSON.stringify(body)});
  let j; try{ j = await r.json(); }catch(e){ throw new Error('Server returned an invalid response'); }
  if(!r.ok || j.error) throw new Error(j.error || r.statusText);
  return j;
}

/* ---------- helpers ---------- */
function boardFromFen(fen){
  const rows = fen.split(' ')[0].split('/'), b = [];
  for(const row of rows){
    const line = [];
    for(const ch of row){ if(/\d/.test(ch)) for(let i=0;i<+ch;i++) line.push('.'); else line.push(ch); }
    b.push(line);
  }
  return b;
}
const sqName = (r,c) => 'abcdefgh'[c] + (8 - r);
const sqRC = n => [8 - +n[1], n.charCodeAt(0) - 97];
const xy = (r,c) => flip ? [(7-c)*100, (7-r)*100] : [c*100, r*100];
const isWhitePiece = p => p >= 'A' && p <= 'Z';
const over = () => OVER.includes(G.pos.status);

function setPos(p){ G.pos = p; cur.board = boardFromFen(p.fen); cur.stm = p.fen.split(' ')[1]; }

function targetsOf(from){
  const t = new Map();
  for(const u of Object.keys(G.pos.legal)) if(u.startsWith(from)) t.set(u.slice(2,4), true);
  return t;
}
function canMove(){ return mode === 'play' && !busy && !over() && cur.stm === human; }

/* ---------- drawing ---------- */
function draw(hideSq){
  const b = cur.board;
  let s = '<defs><radialGradient id="chk"><stop offset="0" stop-color="rgba(255,0,0,1)"/><stop offset=".25" stop-color="rgba(231,0,0,.9)"/><stop offset=".89" stop-color="rgba(169,0,0,0)"/></radialGradient></defs>';
  for(let r=0;r<8;r++) for(let c=0;c<8;c++){
    const [x,y] = xy(r,c);
    s += `<rect x="${x}" y="${y}" width="100" height="100" class="${(r+c)%2 ? 'dk':'lt'}"/>`;
  }
  if(G.last){
    for(const n of [G.last.slice(0,2), G.last.slice(2,4)]){
      const [r,c] = sqRC(n), [x,y] = xy(r,c);
      s += `<rect x="${x}" y="${y}" width="100" height="100" class="hl"/>`;
    }
  }
  if(sel){ const [r,c] = sqRC(sel), [x,y] = xy(r,c); s += `<rect x="${x}" y="${y}" width="100" height="100" class="sel"/>`; }
  if(G.pos.checksq && G.pos.checksq !== '-'){
    const [r,c] = sqRC(G.pos.checksq), [x,y] = xy(r,c);
    s += `<rect x="${x}" y="${y}" width="100" height="100" fill="url(#chk)"/>`;
  }
  // coordinates (inside the squares, like lichess)
  for(let i=0;i<8;i++){
    const rr = flip ? 7-i : i, cc = flip ? 7-i : i;
    // rank labels on the left column, file labels on the bottom row
    const rankSq = [rr, flip ? 7 : 0], fileSq = [flip ? 0 : 7, cc];
    let [x,y] = xy(rankSq[0], rankSq[1]);
    s += `<text class="coord ${(rankSq[0]+rankSq[1])%2 ? 'ondk':'onlt'}" x="${x+6}" y="${y+22}">${8-rankSq[0]}</text>`;
    [x,y] = xy(fileSq[0], fileSq[1]);
    s += `<text class="coord ${(fileSq[0]+fileSq[1])%2 ? 'ondk':'onlt'}" x="${x+84}" y="${y+93}">${'abcdefgh'[fileSq[1]]}</text>`;
  }
  // move hints
  if(sel && canMove()){
    for(const to of targetsOf(sel).keys()){
      const [r,c] = sqRC(to), [x,y] = xy(r,c);
      const [fr,fc] = sqRC(sel);
      const cap = b[r][c] !== '.' || (b[fr][fc].toLowerCase()==='p' && fc !== c);
      s += cap ? `<circle class="ring-hint" cx="${x+50}" cy="${y+50}" r="43"/>`
               : `<circle class="dot-hint" cx="${x+50}" cy="${y+50}" r="15"/>`;
    }
  }
  // pieces
  for(let r=0;r<8;r++) for(let c=0;c<8;c++){
    const p = b[r][c]; if(p === '.') continue;
    if(hideSq && hideSq[0]===r && hideSq[1]===c) continue;
    const [x,y] = xy(r,c), w = isWhitePiece(p);
    s += `<text class="pc ${w?'w':'b'}" x="${x+50}" y="${y+76}">${GLYPH[p.toUpperCase()]}</text>`;
  }
  svg.innerHTML = s;
  svg.style.cursor = canMove() ? 'pointer' : 'default';
}

function pointerToSq(e){
  const rect = svg.getBoundingClientRect();
  const px = (e.clientX - rect.left) / rect.width * 800, py = (e.clientY - rect.top) / rect.height * 800;
  let c = Math.floor(px/100), r = Math.floor(py/100);
  if(c<0||c>7||r<0||r>7) return {px, py, rc:null};
  if(flip){ c = 7-c; r = 7-r; }
  return {px, py, rc:[r,c]};
}

/* ---------- user input ---------- */
svg.addEventListener('pointerdown', e => {
  if(!canMove() || promoCtx) return;
  const {px, py, rc} = pointerToSq(e); if(!rc) return;
  const [r,c] = rc, name = sqName(r,c), p = cur.board[r][c];
  if(sel && targetsOf(sel).has(name)){ e.preventDefault(); attemptMove(sel, name); return; }
  const own = p !== '.' && (isWhitePiece(p) === (human === 'w'));
  if(own){
    e.preventDefault();
    sel = name; drag = {from:name, p};
    try{ svg.setPointerCapture(e.pointerId); }catch(_){}
    draw([r,c]);
    const w = isWhitePiece(p);
    svg.insertAdjacentHTML('beforeend',
      `<text id="dragpiece" class="pc ${w?'w':'b'}" x="${px}" y="${py+26}" style="font-size:96px">${GLYPH[p.toUpperCase()]}</text>`);
  } else { sel = null; draw(); }
});
svg.addEventListener('pointermove', e => {
  if(!drag) return;
  const {px, py} = pointerToSq(e), d = $('#dragpiece');
  if(d){ d.setAttribute('x', px); d.setAttribute('y', py + 26); }
});
function endDrag(e, cancel){
  if(!drag) return;
  const from = drag.from; drag = null;
  const {rc} = pointerToSq(e);
  if(!cancel && rc){
    const to = sqName(rc[0], rc[1]);
    if(to !== from && targetsOf(from).has(to)){ attemptMove(from, to); return; }
  }
  draw();
}
svg.addEventListener('pointerup', e => endDrag(e, false));
svg.addEventListener('pointercancel', e => endDrag(e, true));

function attemptMove(from, to){
  const cands = Object.keys(G.pos.legal).filter(u => u.startsWith(from + to));
  if(cands.length > 1) showPromo(from, to);
  else if(cands.length === 1) commitHuman(cands[0]);
}

function showPromo(from, to){
  promoCtx = {from, to};
  const [r,c] = sqRC(to), [x,y] = xy(r,c);
  const top = (y === 0), white = human === 'w';
  const el = $('#promo');
  let h = `<div class="stack ${top ? 'down':'up'}" style="left:${x/8}%">`;
  for(const k of ['Q','R','B','N']){
    const ch = GLYPH[k];
    h += `<button data-p="${k.toLowerCase()}" title="${k}">${ch}</button>`;
  }
  el.innerHTML = h + '</div>';
  el.classList.add('on');
  el.onclick = ev => {
    const b = ev.target.closest('button');
    el.classList.remove('on'); promoCtx = null; sel = null;
    if(b) commitHuman(from + to + b.dataset.p); else draw();
  };
}

async function commitHuman(uci){
  busy = true; sel = null;
  const g = gameId;
  try{
    const pos = await api('/api/pos', {moves: G.moves.concat(uci)});
    if(g !== gameId) return;
    pushMove(uci, pos);
  }catch(err){ busy = false; fail(err); return; }
  busy = false;
  afterPos();
}

function pushMove(uci, pos){
  G.sans.push(G.pos.legal[uci] || uci);
  G.moves.push(uci);
  G.last = uci;
  setPos(pos);
}

/* ---------- game flow ---------- */
function afterPos(){
  draw(); renderMoves(); renderStatus(); markTurn();
  if(mode === 'play' && !over() && cur.stm !== human && !busy) engineTurn();
}

async function engineTurn(){
  busy = true; renderStatus();
  const g = gameId, lvl = LEVELS[+$('#level').value];
  try{
    const res = await api('/api/go', {moves:G.moves, movetime:lvl.t, depth:lvl.d, learn:true});
    if(g !== gameId) return;
    if(!res.bestmove || res.bestmove === '0000' || !res.pos) throw new Error('Engine returned no move');
    pushMove(res.bestmove, res.pos); setEval(res.score);
  }catch(err){ if(g === gameId){ busy = false; fail(err); } return; }
  busy = false;
  afterPos();
}

async function newGame(){
  mode = 'play'; gameId++; busy = false; sel = null; drag = null;
  const choice = $('#side').value;
  human = choice === 'r' ? (Math.random() < .5 ? 'w' : 'b') : choice;
  flip = human === 'b';
  G = {moves:[], sans:[], last:null, pos:{fen:START, status:'ok', checksq:'-', legal:{}}};
  setPos(G.pos); setEval(null); setPlayers(); draw(); renderMoves(); renderStatus();
  const g = gameId;
  try{
    const pos = await api('/api/pos', {moves:[]});
    if(g !== gameId) return;
    setPos(pos);
  }catch(err){ fail(err); return; }
  afterPos();
}

async function undo(){
  if(mode !== 'play' || busy || !G.moves.length) return;
  gameId++; const g = gameId;
  let n = G.moves.length - 1;                      // remove one ply...
  const stmAfter = (n % 2 === 0) ? 'w' : 'b';
  if(stmAfter !== human && n > 0) n--;             // ...or two, so it is your move again
  const moves = G.moves.slice(0, n);
  try{
    const pos = await api('/api/pos', {moves});
    if(g !== gameId) return;
    G.moves = moves; G.sans = G.sans.slice(0, n); G.last = n ? moves[n-1] : null;
    setPos(pos); sel = null;
  }catch(err){ fail(err); return; }
  busy = false; afterPos();
}

/* ---------- UI bits ---------- */
function setPlayers(wName, bName){
  if(mode === 'play'){
    const lv = LEVELS[+$('#level').value].n;
    wName = human === 'w' ? 'You' : 'Engine \u00B7 ' + lv;
    bName = human === 'b' ? 'You' : 'Engine \u00B7 ' + lv;
  }
  const bottom = flip ? 'b' : 'w';
  const set = (el, color) => {
    el.querySelector('.dot').className = 'dot ' + color;
    el.querySelector('.pname').textContent = color === 'w' ? wName : bName;
    el.dataset.color = color;
  };
  set($('#botPlayer'), bottom); set($('#topPlayer'), bottom === 'w' ? 'b' : 'w');
}
function markTurn(){
  for(const el of [$('#topPlayer'), $('#botPlayer')])
    el.classList.toggle('turn', !over() && el.dataset.color === cur.stm);
}
function renderStatus(msg){
  const el = $('#status'); el.className = 'status';
  const st = G.pos.status, who = cur.stm === 'w' ? 'White' : 'Black', other = cur.stm === 'w' ? 'Black' : 'White';
  let t = '';
  if(msg){ t = msg; }
  else if(st === 'mate'){ t = `Checkmate \u2014 ${other} wins`; el.classList.add('over'); }
  else if(st === 'stalemate'){ t = 'Draw by stalemate'; el.classList.add('over'); }
  else if(st === 'fifty'){ t = 'Draw by the 50-move rule'; el.classList.add('over'); }
  else if(st === 'repetition'){ t = 'Draw by threefold repetition'; el.classList.add('over'); }
  else if(st === 'material'){ t = 'Draw by insufficient material'; el.classList.add('over'); }
  else if(mode === 'play' && busy && cur.stm !== human){ el.innerHTML = '<span class="spin"></span> Engine is thinking\u2026'; return; }
  else if(mode === 'play'){ t = (st === 'check' ? 'Check! ' : '') + 'Your move'; if(st === 'check') el.classList.add('chk'); }
  else { t = (st === 'check' ? 'Check! ' : '') + `${who} to move`; if(st === 'check') el.classList.add('chk'); }
  el.textContent = t;
}
function fail(err){
  console.error(err);
  const el = $('#status'); el.className = 'status err'; el.textContent = 'Error: ' + err.message;
}
function renderMoves(){
  const box = $('#moves');
  if(!G.sans.length){ box.innerHTML = '<div class="empty">No moves yet.</div>'; return; }
  let h = '';
  for(let i=0;i<G.sans.length;i+=2){
    const a = G.sans[i], b = G.sans[i+1];
    const ca = (i === G.sans.length-1) ? ' cur' : '', cb = (i+1 === G.sans.length-1) ? ' cur' : '';
    h += `<div class="mv"><span class="n">${i/2+1}.</span><span><span class="m${ca}">${a}</span></span><span>${b ? `<span class="m${cb}">${b}</span>` : ''}</span></div>`;
  }
  box.innerHTML = h; box.scrollTop = box.scrollHeight;
}
function setEval(sc){
  let p = .5, txt = '0.0';
  if(sc){
    if(sc.mate != null){ p = sc.mate > 0 ? 1 : 0; txt = (sc.mate > 0 ? '' : '-') + 'M' + Math.abs(sc.mate); }
    else if(sc.cp != null){ p = 1/(1+Math.exp(-sc.cp/300)); txt = (sc.cp>=0?'+':'') + (sc.cp/100).toFixed(1); }
  }
  const f = $('#evalfill'), t = $('#evaltxt');
  f.className = flip ? 'top' : 'bot';
  f.style.height = (p*100) + '%'; t.textContent = txt;
  // keep the label on the dark half of the bar
  const whiteBig = p >= .5;
  t.className = (whiteBig === !flip) ? 'hi' : 'lo';
  t.style.color = whiteBig ? '#333' : '#ddd';
  if(whiteBig){ t.style.top = flip ? '3px' : 'auto'; t.style.bottom = flip ? 'auto' : '3px'; }
  else { t.style.top = flip ? 'auto' : '3px'; t.style.bottom = flip ? '3px' : 'auto'; }
}

/* ---------- tabs ---------- */
document.querySelectorAll('.tabs button').forEach(b => b.onclick = () => {
  document.querySelectorAll('.tabs button').forEach(x => x.classList.toggle('on', x === b));
  document.querySelectorAll('.sec').forEach(s => s.classList.toggle('on', s.id === 'tab-' + b.dataset.tab));
  if(b.dataset.tab === 'arena'){ gameId++; busy = false; mode = 'arena'; sel = null; setPlayers('A', 'B'); draw(); renderStatus('Set up the two engines, then press Start arena.'); }
  else { arena.id++; arena.running = false; syncArenaButtons(); newGame(); }
});

/* ---------- play controls ---------- */
const lvOpts = LEVELS.map((l,i) => `<option value="${i}">${l.n}</option>`).join('');
$('#level').innerHTML = lvOpts; $('#level').value = 3;
$('#lvA').innerHTML = lvOpts; $('#lvA').value = 4;
$('#lvB').innerHTML = lvOpts; $('#lvB').value = 2;
$('#btnNew').onclick = newGame;
$('#btnUndo').onclick = undo;
$('#btnFlip').onclick = () => { flip = !flip; setPlayers(); draw(); setEvalRedraw(); };
$('#level').onchange = () => { if(mode === 'play') setPlayers(); };
function setEvalRedraw(){ const t = $('#evaltxt').textContent; const cp = t.startsWith('M')||t.startsWith('-M') ? null : parseFloat(t)*100;
  if(cp !== null && !isNaN(cp)) setEval({cp}); else if(t.includes('M')) setEval({mate: t.startsWith('-') ? -1 : 1}); }
$('#btnPgn').onclick = async () => {
  let out = '';
  for(let i=0;i<G.sans.length;i+=2) out += `${i/2+1}. ${G.sans[i]} ${G.sans[i+1] || ''} `;
  out = out.trim();
  try{ await navigator.clipboard.writeText(out); $('#btnPgn').textContent = 'Copied!'; }
  catch(_){ prompt('Copy the moves:', out); }
  setTimeout(() => $('#btnPgn').textContent = 'Copy moves', 1200);
};

/* ---------- arena ---------- */
const arena = {id:0, running:false};
function syncArenaButtons(){ $('#btnArena').disabled = arena.running; $('#btnArenaStop').disabled = !arena.running; }
function cfg(side){
  const lvl = LEVELS[+$('#lv' + side).value], learn = $('#ln' + side).checked;
  return {lvl, learn, name: `${side} \u00B7 ${lvl.n}${learn ? '' : ' (base eval)'}`};
}
$('#btnArenaStop').onclick = () => { arena.id++; arena.running = false; syncArenaButtons(); renderStatus('Arena stopped.'); };
$('#btnArena').onclick = async () => {
  const id = ++arena.id; arena.running = true; syncArenaButtons();
  mode = 'arena'; gameId++; busy = false;
  const A = cfg('A'), B = cfg('B');
  const N = Math.max(1, Math.min(200, +$('#nGames').value || 1));
  const rnd = +$('#rndPlies').value, delay = +$('#delay').value;
  $('#nameA').textContent = A.name; $('#nameB').textContent = B.name;
  const score = {A:0, D:0, B:0};
  const upd = () => { $('#sA').textContent = score.A; $('#sD').textContent = score.D; $('#sB').textContent = score.B; };
  upd(); $('#gamesTable tbody').innerHTML = '';
  try{
    for(let gi=0; gi<N && arena.id===id; gi++){
      const aWhite = gi % 2 === 0;
      G = {moves:[], sans:[], last:null, pos:null};
      setPos(await api('/api/pos', {moves:[]}));
      if(arena.id !== id) return;
      setPlayers(aWhite ? A.name : B.name, aWhite ? B.name : A.name);
      setEval(null); draw(); renderMoves(); renderStatus(`Game ${gi+1} of ${N}`);
      for(let k=0; k<rnd && arena.id===id; k++){          // random opening for variety
        const ms = Object.keys(G.pos.legal); if(!ms.length) break;
        const u = ms[Math.floor(Math.random()*ms.length)];
        const pos = await api('/api/pos', {moves: G.moves.concat(u)});
        if(arena.id !== id) return;
        pushMove(u, pos); draw(); renderMoves(); markTurn(); await sleep(Math.min(delay, 250));
      }
      let reason = '';
      while(arena.id === id){
        if(over()) break;
        if(G.moves.length >= 300){ reason = 'move limit'; break; }
        const whiteToMove = cur.stm === 'w', c = (whiteToMove === aWhite) ? A : B;
        markTurn(); renderStatus(`Game ${gi+1} of ${N} \u2014 ${c.name} thinking\u2026`);
        const res = await api('/api/go', {moves:G.moves, movetime:c.lvl.t, depth:c.lvl.d, learn:c.learn});
        if(arena.id !== id) return;
        if(!res.bestmove || res.bestmove === '0000' || !res.pos) break;
        pushMove(res.bestmove, res.pos); setEval(res.score);
        draw(); renderMoves(); markTurn(); await sleep(delay);
      }
      if(arena.id !== id) return;
      let result = '\u00BD-\u00BD', win = null;
      const st = G.pos.status;
      if(st === 'mate'){ win = cur.stm === 'w' ? 'b' : 'w'; result = win === 'w' ? '1-0' : '0-1'; reason = 'checkmate'; }
      else if(!reason) reason = {stalemate:'stalemate', fifty:'50-move rule', repetition:'repetition', material:'insufficient material'}[st] || 'draw';
      if(win === null) score.D++; else if((win === 'w') === aWhite) score.A++; else score.B++;
      upd(); renderStatus(`Game ${gi+1}: ${result} (${reason})`);
      $('#gamesTable tbody').insertAdjacentHTML('beforeend',
        `<tr><td>#${gi+1}</td><td>${aWhite?'A':'B'} (W) vs ${aWhite?'B':'A'} (B)</td><td><b>${result}</b></td><td>${reason}, ${Math.ceil(G.moves.length/2)} moves</td></tr>`);
      await sleep(Math.max(delay, 600));
    }
    if(arena.id === id){
      renderStatus(`Arena finished \u2014 A ${score.A} : ${score.D} : ${score.B} B`);
    }
  }catch(err){ fail(err); }
  if(arena.id === id){ arena.running = false; syncArenaButtons(); }
};

/* ---------- start ---------- */
api('/api/info').then(i => {
  $('#learnNote').textContent = i.learned_games > 0
    ? `Learned eval is trained on ${i.learned_games} self-play games. Untick it for an engine to use the plain evaluation.`
    : 'No training data yet (menu 2 "Train" in the engine), so "learned eval" currently behaves like the base eval.';
}).catch(() => {});
newGame();
})();
</script>
</body>
</html>
'''

if __name__ == "__main__":
    main()
