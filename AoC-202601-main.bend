# https://adventofcode.com/2026/day/1

import Base
import ./AoC-202601-data.bend as D
import ./debug.bend as Debug
import ./String.bend as String
import ./List.bend as List

def compose(-A: Type, -B: Type, -C: Type, f: B -> C, g: A -> B, x: A) -> C:
  f(g(x))

# type Count is Data:
#   Count{value:Nat,count:Nat}
def Count() -> Data:
  Sigma<&2, &2, String, _ => Nat>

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

def debug(-A: Data, msg: String, show: A -> String, +x: A) -> A:
  Debug.trace(A, msg ++ ": " ++ show(x), x)

def List2.sumBy.go(xs: +List<Nat>, +acc: Map<&2, Nat>) -> +List<Count>:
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
      debug(
        +List<Count>,
        "take",
        List.tcshow(&2, Count, Count.show),
        List.take(
          &2,
          Count,
          debug(
            +List<Count>,
            "sort",
            List.tcshow(&2, Count, Count.show),
            List.sort(
              Count,
              x => y => x1(Count.snd(x), Count.snd(y)),
              debug(
                +List<Count>,
                "sumBy",
                List.tcshow(&2, Count, Count.show),
                List2.sumBy(
                  debug(
                    +List<Nat>,
                    "map",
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
    IO.print(Nat.show(exec1(D.test1)))
    IO.print(Nat.show(exec1(D.data1)))
    IO.print(Nat.show(exec2(D.test1)))
    IO.print(Nat.show(exec2(D.data1)))
