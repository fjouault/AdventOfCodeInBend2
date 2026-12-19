# https://adventofcode.com/2026/day/5

import Base
import ./AoC-202605-data.bend as D
import ./debug.bend as Debug
import ./String.bend as String
import ./lib.bend as L
import ./List.bend as List
import ./Char.bend as Char
import ./Nat.bend as Nat
import ./Re.bend as Re
import ./MyResult.bend as MyResult
import ./IO.bend as IO

def debug()->Bool:
  False{}

type Explo is Data:
  Explo{frontier: Set(), visited: Set()}

def MyResult(-a: Quant, -A: Kind(a))->Kind(a):
  MyResult.MyResult(a, A)

type Button is Data:
  Digit{value: Nat}
  Times{value: Nat}
  DividesBy{value: Nat}
  Replace{old: Nat, new: Nat}
  Bksp{}
  Oct{}
  Invalid{s: String}

def Button.from_string.digit(
  +s: String, +c: Char, f: Nat -> Button
) -> Button:
  L.If(
    Button,
    (c >= '0' : Char),
    _ => L.If(
      Button,
      (c <= '9' : Char),
      _ => Maybe.default(
        &2,
        Button,
        Maybe.map(
          &2,
          Nat,
          Button,
          n => f(n),
          Nat.read(SCon{c, SNil{}})
        ),
        Invalid{s}
      ),
      _ => Invalid{s}
    ),
    _ => Invalid{s}
  )

def Button.from_string.Replace(
  s: String, m: Re.Match
)->MyResult(&2, Button):
  match m:
    case [_, Some{from}, Some{to}]:
      +s = s
      do MyResult<&2, Button>:
        from: Nat <- Nat.parser(
          Re.Span.get(from, s)
        )
        to: Nat <- Nat.parser(
          Re.Span.get(to, s)
        )
        Done{Replace{from, to}}
    case _:
      Fail{
        "error converting replace button from: "++
        Re.Match.show(m)
      }

def Button.from_string.Times(
  s: String, m: Re.Match
)->MyResult(&2, Button):
  match m:
    case [_, Some{value}]:
      do MyResult<&2, Button>:
        value: Nat <- Nat.parser(
          Re.Span.get(value, s)
        )
        Done{Times{value}}
    case _:
      Fail{
        "error converting times button from: "++
        Re.Match.show(m)
      }

def Button.from_string.DividesBy(
  s: String, m: Re.Match
)->MyResult(&2, Button):
  match m:
    case [_, Some{value}]:
      do MyResult<&2, Button>:
        value: Nat <- Nat.parser(
          Re.Span.get(value, s)
        )
        Done{DividesBy{value}}
    case _:
      Fail{
        "error converting divides by button from: "++
        Re.Match.show(m)
      }

def Button.from_string.Digit(
  s: String, m: Re.Match
)->MyResult(&2, Button):
  match m:
    case [_, Some{value}]:
      do MyResult<&2, Button>:
        value: Nat <- Nat.parser(
          Re.Span.get(value, s)
        )
        Done{Digit{value}}
    case _:
      Fail{
        "error converting digit button from: "++
        Re.Match.show(m)
      }

def Button.from_string(s: String) -> Button:
  MyResult.default(
    &2, Button,
    do MyResult<&2, Button>:
      re_oct: Re.Regex <- Re.compile("\\[oct\\]")
      re_bksp: Re.Regex <- Re.compile("\\[bksp\\]")
      re_replace: Re.Regex <- Re.compile("\\[([0-9])->([0-9])\\]")
      re_times: Re.Regex <- Re.compile("\\[\\*([0-9])\\]")
      re_div: Re.Regex <- Re.compile("\\[/([0-9])\\]")
      re_digit: Re.Regex <- Re.compile("\\[([0-9])\\]")
      Re.parse_line(
        Button, [
          Re.Syntax{re_oct, s=>m=>Done{Oct{}}},
          Re.Syntax{re_bksp, s=>m=>Done{Bksp{}}},
          Re.Syntax{re_replace, Button.from_string.Replace},
          Re.Syntax{re_times, Button.from_string.Times},
          Re.Syntax{re_div, Button.from_string.DividesBy},
          Re.Syntax{re_digit, Button.from_string.Digit},
        ], s, []
      ),
    Invalid{""}
  )

# def Button.from_string(s: String) -> Button:
#   match s:
#     case +s:
#       match s:
#         case SNil{}:
#           Invalid{s}
#         case SCon{'[', cs}:
#           match cs:
#             case "oct]":
#               Oct{}
#             case "bksp]":
#               Bksp{}
#             case SCon{c1, SCon{'-', SCon{'>', SCon{c2, "]"}}}}:
#               Button.from_string.digit(
#                 s,
#                 c1,
#                 from => Button.from_string.digit(
#                   s,
#                   c2,
#                   to => Replace{from, to}
#                 )
#               )
#             case SCon{'*', SCon{c, "]"}}:
#               Button.from_string.digit(s, c, n => Times{n})
#             case SCon{'/', SCon{c, "]"}}:
#               Button.from_string.digit(s, c, n => DividesBy{n})
#             case SCon{c, "]"}:
#               Button.from_string.digit(s, c, n => Digit{n})
#             case _:
#               Invalid{s}
#         case _:
#           Invalid{s}

def Button.show(b: Button) -> String:
  match b:
    case Digit{value}:
      "[" ++ Nat.show(value) ++ "]"
    case Times{value}:
      "[*" ++ Nat.show(value) ++ "]"
    case DividesBy{value}:
      "[/" ++ Nat.show(value) ++ "]"
    case Replace{old, new}:
      "[" ++ Nat.show(old) ++ "->" ++ Nat.show(new) ++ "]"
    case Bksp{}:
      "[bksp]"
    case Oct{}:
      "[oct]"
    case Invalid{s}:
      "?" ++ s ++ "?"

type Keypad is Data:
  Keypad{buttons: +List<Button>}

def Keypad.show(k: Keypad) -> String:
  match k:
    case Keypad{buttons}:
      "Keypad{" ++ List.tcshow(&2, Button, Button.show, buttons) ++ "}"

def Keypad.from_string(s: String) -> Keypad:
  Keypad{
    List.map2(
      String,
      Button,
      Button.from_string,
      Debug.ctrace(
        +List<String>,
        debug,
        _=>"split",
        String.tcsplit(s, ' ')
      )
    )
  }

# Fancy Microwave
# def FM.initial()->Nat:
#   0n
# def FM.actions(config:Nat)->Keypad:

def U32.oct.go(f: Nat, +x: U32, +acc: String) -> String:
  match f:
    case 0n:
      acc
    case 1n+fp:
      d = U32.and(x, 7)
      Bool.pick(
        String,
        U32.is_eq(x, 0),
        L.If(
          String,
          String.eq(acc, ""),
          unit => "0",
          unit => acc
        ),
        U32.oct.go(
          fp,
          U32.shrn(x, 3n),
          SCon{Chr{(Char.to_u32('0') + d : U32)}, acc}
        )
      )

def U32.oct(x: U32) -> String:
  U32.oct.go(11n, x, "")

def U32.parse(x: String) -> U32:
  Maybe.default(&2, U32, U32.read(x), 0)

def exec(action: Button, +config: String) -> String:
  match action:
    case Digit{+value}:
      L.If(
        String,
        String.eq(config, "0"),
        _ => Nat.show(value),
        _ => config ++ Nat.show(value)
      )
    case Times{value}:
      Nat.show((Nat.parse(config) * value : Nat))
    case DividesBy{value}:
      Nat.show((Nat.parse(config) / value : Nat))
    case Replace{old, new}:
      String.replace(
        String.head(Nat.show(old), '0'),
        String.head(Nat.show(new), '0'),
        config
      )
    case Bksp{}:
      match config:
        case SNil{}:
          "0"
        case SCon{_, SNil{}}:
          "0"
        case _:
          String.reverse(
            String.tail(String.reverse(config))
          )
    case Oct{}:
      U32.oct(U32.parse(config))
    case Invalid{s}:
      s

# Generated by Bendpad from Explo (proj): kept up to date; make it editable in Bendpad to change it by hand.
def Explo.frontier(x: Explo) -> Set():
  match x:
    case Explo{v, _}:
      v

# Generated by Bendpad from Explo (proj): kept up to date; make it editable in Bendpad to change it by hand.
def Explo.visited(x: Explo) -> Set():
  match x:
    case Explo{_, v}:
      v

def execMax4(action: Button, +config: String) -> String:
  +ret = exec(action, config)
  L.If(
    String,
    Nat.is_gt(String.length(ret), 4n),
    unit => config,
    unit => ret
  )

def Explo.add(explo: Explo, +x: String) -> Explo:
  match explo:
    case Explo{+frontier, +visited}:
      L.If(
        Explo,
        Pair.snd(
          Map<&2, Unit>,
          Bool,
          Set.has(visited, x)
        ),
        _ => explo,
        _ => Explo{
          Set.add(frontier, x),
          Set.add(visited, x)
        }
      )

def trace(-A: Data, msg: String, enabled: Bool, +x: A) -> A:
  L.If(
    A,
    enabled,
    _ => Debug.trace(A, msg, x),
    _ => x
  )

def explore.go(
  buttons: +List<Button>,
  +config: String,
  explo: Explo
) -> Explo:
  match buttons:
    case Nil{}:
      explo
    case Con{+button, t}:
      ret = explore.go(t, config, Explo.add(
        explo,
        execMax4(button, config)
      ))
      trace(
        Explo,
        config ++ "-" ++ Button.show(button) ++ "->" ++ execMax4(button, config),
        False{},
        ret
      )

def Set.sum(set: Set()) -> Nat:
  List.sum(List.map2(
    String,
    Nat,
    Nat.parse,
    Set.to_list(set)
  ), 0n)

def Set.is_empty(set: Set()) -> Bool:
  Nat.is_eq(Set.size(set), 0n)

def explore(
  depth: Nat,
  configs: +List<String>,
  keypad: Keypad,
  +explo: Explo
) -> Set():
  match depth:
    case 0n:
      Explo.visited(explo)
    case 1n+depthp:
      match configs:
        case Nil{}:
          L.If(
            Set,
            Set.is_empty(Explo.frontier(explo)),
            _ => Explo.visited(explo),
            _ => explore(
              depthp,
              Set.to_list(Explo.frontier(explo)),
              Debug.ctrace(
                Keypad,
                debug,
                _=>"status: (#visited=" ++ Nat.show(
                  Set.size(Explo.visited(explo))
                ) ++ ",#frontier=" ++ Nat.show(
                  Set.size(Explo.frontier(explo))
                ) ++ ") " ++ Nat.show(Set.sum(
                  Explo.visited(explo)
                )),
                keypad
              ),
              Explo{MTip{}, Explo.visited(explo)}
            )
          )
        case Con{config, t}:
          match keypad:
            case Keypad{+buttons}:
              explore(
                depth,
                t,
                keypad,
                explore.go(
                  buttons,
                  config,
                  explo
                )
              )

def Explo.new() -> Explo:
  Explo{MTip{}, MTip{}}

def main() -> IO(Unit):
  do IO<Unit>:
    L.If(
      IO(Unit),
      debug,
      _=>IO.print(
        Keypad.show(
          Keypad.from_string(D.test1)
        )
      ),
      _=>IO.pure(Unit, Unit{})
    )
    IO.assert_nat(
      "part1, test1",
      Set.sum(
        explore(
          3n,
          ["0"],
          Keypad.from_string(D.test1),
          Explo.new()
        )
      ), 4268n
    )
    IO.assert_nat(
      "part1, data1",
      Set.sum(
        explore(
          3n,
          ["0"],
          Keypad.from_string(D.data1),
          Explo.new()
        )
      ), 24359n
    )
    IO.assert_nat(
      "part2, test1",
      Set.sum(
        explore(
          100n,
          ["0"],
          Keypad.from_string(D.test1),
          Explo.new()
        )
      ), 35332647n
    )
    IO.assert_nat(
      "part2, data1",
      Set.sum(
        explore(
          100n,
          ["0"],
          Keypad.from_string(D.data1),
          Explo.new()
        )
      ), 37891524n
    )

