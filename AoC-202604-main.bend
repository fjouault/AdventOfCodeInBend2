# https://adventofcode.com/2026/day/4

import Base
import ./AoC-202604-data.bend as D
import ./debug.bend as Debug
import ./String.bend as String
import ./lib.bend as L
import ./List.bend as List
import ./IO.bend as IO

def debug()->Bool:
  False{}

type Code is Data:
  Code{data: +List<Char>, len: Nat}

def Code.new(+len: Nat) -> Code:
  Code{List.tcreplicate(Char, len, '?'), len}

def Code.get(self: Code, index: Nat) -> Char:
  match self:
    case Code{data, len}:
      Maybe.default(&2, Char, List.get(&2, Char, data, (index % len : Nat)), 'x')

def Code.set(self: Code, index: Nat, value: Char) -> Code:
  match self:
    case Code{data, +len}:
      Code{
        List.set(&2, Char, data, (index % len : Nat), value),
        len
      }

def Code.len(self: Code) -> Nat:
  match self:
    case Code{data, len}:
      len

def Code.show(self: Code) -> String:
  match self:
    case Code{data, len}:
      "Code{" ++ List.tcshow(&2, Char, Char.show, data) ++ "}"

# def try.go(c:Char,code_co:Array<U32>&U32,arrayIndex:U32)->Maybe<Array<U32>>:
#   match code_co:
#     case (code,+co):
def try(s: String, +code: Code, +index: Nat) -> Maybe<&2, Code>:
  match s:
    case SNil{}:
      Some{code}
    case SCon{+c, +cs}:
      +co = Code.get(code, index)
      do Maybe<&2, Code>:
        +code : Code <- L.If(
          Maybe<&2, Code>,
          Char.is_eq(c, co),
          _ => Some{code},
          _ => L.If(
            Maybe<&2, Code>,
            Char.is_eq('?', c),
            _ => Some{code},
            _ => L.If(
              Maybe<&2, Code>,
              Char.is_eq('?', co),
              _ => Some{Code.set(code, index, c)},
              _ => None{}
            )
          )
        )
        try(
          cs,
          code,
          1n+index
        )

def process1.go(fuel: Nat, +s: String, +len: Nat) -> Maybe<&2, Code>:
  match fuel:
    case 0n:
      None{}
    case 1n+p:
      +code = try(s, Code.new(len), 0n)
      L.If(
        Maybe<&2, Code>,
        Maybe.is_none(&2, Code, code),
        _ => process1.go(p, s, 1n+len),
        _ => code
      )

def process1(+s: String) -> Nat:
  len = {3n : Nat}
  +code = process1.go(String.length(s), s, 1n)
  Debug.ctrace(
    Nat, debug,
    _=>s ++ ": " ++ Maybe.show(&2, Code, Code.show, code),
    Code.len(Maybe.default(&2, Code, code, Code.new(0n)))
  )

def exec1.loop(xs: +List<String>, acc: Nat) -> Nat:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      exec1.loop(t, (acc + process1(h) : Nat))

def exec1(s: String) -> Nat:
  +rows = String.tcsplit(s, '\n')
  exec1.loop(rows, 0n)

def exec2(s: String) -> Nat:
  exec1(String.tcjoin(String.tcsplit(s, '\n'), ""))

def main() -> IO(Unit):
  do IO<Unit>:
    IO.assert_nat(
      "part1, test1",
      exec1(D.test1), 16n
    )
    IO.assert_nat(
      "oart1, data1",
      exec1(D.data1), 7947n
    )
    IO.assert_nat(
      "part2, test2",
      exec2(D.test2), 16n
    )
    IO.assert_nat(
      "part2, data1",
      exec2(D.data1), 1759n
    )
