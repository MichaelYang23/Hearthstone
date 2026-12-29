import DiffTest.Cases
import DiffTest.Json

/-!
# 差分测试：Lean 模型这一侧的程序 `ygodiff`

从标准输入一行读一个 JSON 命令，往标准输出写一行 JSON 回答（`scripts/difftest/lean_side.py` 用它）：

* `{"cmd": "cases"}`：所有用例（`DiffTest.Cases`）的名字和打法的长度；
* `{"cmd": "load", "case": i}`：从第 `i` 个用例的初始局面开始，回答局面（`State.toJson`，包括所有合法动作）和打法；
* （`load` 的回答里 `fakeCards` 是局面里假想的卡的名字，ygopro 里没有它们）
* `{"cmd": "step", "legal": k}`：做现在第 `k` 个合法动作，回答新的局面；
* `{"cmd": "line", "j": j}`：做打法里的第 `j` 个动作（不合法的话回答 `error`，`action` 是这个动作在现在的局面里的写法，
  和合法动作的写法一样：比如召唤规则的特殊召唤的代价的种类）；
* `{"cmd": "back"}`：退回上一步。
-/

open Lean YuGiOh YuGiOh.DiffTest

def reply (j : Json) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn j.compress
  out.flush

def errorJson (msg : String) : Json := Json.mkObj [("error", msg)]

def casesArray : Array Case := cases.toArray

/-- 读命令、回答，直到输入结束。`hist` 是走过的局面（最前面的是现在的），`line` 是这个用例的打法 -/
partial def loop (stdin : IO.FS.Stream) (hist : List State) (line : Array Action) : IO Unit := do
  let l ← stdin.getLine
  if l.isEmpty then return
  match Json.parse l with
  | .error e => reply (errorJson e); loop stdin hist line
  | .ok j =>
    let cmd := (j.getObjValAs? String "cmd").toOption.getD ""
    let num := fun (key : String) => (j.getObjValAs? Nat key).toOption.getD 0
    match cmd, hist with
    | "cases", _ =>
      reply (Json.mkObj [("cases", Json.arr (casesArray.map fun c =>
        Json.mkObj [("name", c.name), ("hasLine", c.hasLine), ("lineLength", c.line.length)]))])
      loop stdin hist line
    | "load", _ =>
      match casesArray[num "case"]? with
      | some c =>
        reply (Json.mkObj [("state", State.toJson c.state),
          ("line", Json.arr (c.line.map Action.toJson).toArray),
          ("fakeCards", Json.arr ((fakeCards c.state).map Json.str).toArray)])
        loop stdin [c.state] c.line.toArray
      | none => reply (errorJson "no such case"); loop stdin hist line
    | "step", s :: _ =>
      match (legal s)[num "legal"]? with
      | some a =>
        match s.step a with
        | some t => reply (Json.mkObj [("state", State.toJson t)]); loop stdin (t :: hist) line
        | none => reply (errorJson "illegal"); loop stdin hist line
      | none => reply (errorJson "no such action"); loop stdin hist line
    | "line", s :: _ =>
      match line[num "j"]? with
      | some a =>
        match s.step a with
        | some t => reply (Json.mkObj [("state", State.toJson t)]); loop stdin (t :: hist) line
        | none => reply ((errorJson "illegal").setObjVal! "action" (Action.toJsonIn s a)); loop stdin hist line
      | none => reply (errorJson "no such action"); loop stdin hist line
    | "back", _ :: t :: rest =>
      reply (Json.mkObj [("state", State.toJson t)]); loop stdin (t :: rest) line
    | _, _ => reply (errorJson s!"bad command {cmd}"); loop stdin hist line

def main : IO Unit := do
  loop (← IO.getStdin) [] #[]
