# https://adventofcode.com/2026/day/1

import Base
import ./AoC-202601-data.bend as D
import ./debug.bend as Debug
import ./String.bend as String
import ./List.bend as List
import ./Pair2.bend as Pair2
import ./lib.bend as L
import ./IO.bend as IO

def debug()->Bool:
  False{}

def compose(-A: Type, -B: Type, -C: Type, f: B -> C, g: A -> B, x: A) -> C:
  f(g(x))

# type Count is Data:
#   Count{value:Nat,count:Nat}
def Count() -> Data:
  Pair2.Pair2(String,Nat)
def Count.fst(c: Count) -> String:
  match c:
    case Tuple{fst, snd}:
      fst

def Count.snd(c: Count) -> Nat:
  match c:
    case Tuple{fst, snd}:
      snd

def Count.show(c: Count) -> String:
  match c:
    case Tuple{fst, snd}:
      "Tuple{" ++ fst ++ ", " ++ Nat.show(snd) ++ "}"

def List2.sumBy.go(
  xs: +List<Nat>,
  +acc: Map<&2, Nat>
) -> +List<Count>:
  match xs:
    case Nil{}:
      Map.to_list(
        &2,
        Nat,
        acc
      )
    case Con{h, t}:
      +key = Nat.show(h)
      List2.sumBy.go(
        t,
        Map.set(
          &2,
          Nat,
          acc,
          key,
          1n+Pair.snd(Map<&2, Nat>, Nat, Map.get(Nat, 0n, acc, key))
        )
      )

def List2.sumBy(xs: +List<Nat>) -> +List<Count>:
  List2.sumBy.go(xs, MTip{})

def exec(~x1: Nat -> Nat -> Bool, s: String) -> Nat:
  List.product(
    List.map2(
      Count,
      Nat,
      x => Maybe.default(&2, Nat, Nat.read(Count.fst(x)), 0n),
      Debug.cdebug(
        +List<Count>,
        debug,
        _=>"take",
        List.tcshow(&2, Count, Count.show),
        List.take(
          &2,
          Count,
          Debug.cdebug(
            +List<Count>,
            debug,
            _=>"sort",
            List.tcshow(&2, Count, Count.show),
            List.sort(
              Count,
              x => y => x1(Count.snd(x), Count.snd(y)),
              Debug.cdebug(
                +List<Count>,
                debug,
                _=>"sumBy",
                List.tcshow(&2, Count, Count.show),
                List2.sumBy(
                  Debug.cdebug(
                    +List<Nat>,
                    debug,
                    _=>"map",
                    List.tcshow(&2, Nat, Nat.show),
                    List.map2(
                      String,
                      Nat,
                      s => Maybe.default(&2, Nat, Nat.read(s), 0n),
                      String.tcsplit(s, '\n')
                    )
                  )
                )
              )
            )
          ),
          3n
        )
      )
    ),
    1n
  )

def exec1(s: String) -> Nat:
  exec(Nat.is_ge, s)

def exec2(s: String) -> Nat:
  exec(Nat.is_le, s)

def main() -> IO(Unit):
  do IO<Unit>:
    IO.assert_nat(
      "part1, test1"
      exec1(D.test1),
      186276n
    )
    IO.assert_nat(
      "part1, data1",
      exec1(D.data1), 134626765n)
    IO.assert_nat(
      "part2, test1",
      exec2(D.test1), 193050n
    )
    IO.assert_nat(
      "part2, data1",
      exec2(D.data1), 220355787n
    )
