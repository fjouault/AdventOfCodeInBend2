# https://adventofcode.com/2026/day/2

import Base
import ./AoC-202602-data.bend as D
import ./IO.bend as IO

# 012345
# roygbv
def com() -> String:
  " pos c   plus c   plus
  0   0   6.   1.  1.   2.  2
  1.  0.  5.   1   6.       1
  2.  0.  4.   1.  5.       6
  3.  0.  3.   1.  4.       5
  4.  0.  2.   1.  3.       4
  5.  0.  1.   1.  2.       3
  ->
  plus = 6-(pos+6-c)%6
"

def exec(prog: +List<Nat>, +pos: Nat) -> Nat:
  match prog:
    case Nil{}:
      pos
    case Con{c, cs}:
      newPos = (pos + 6n - (pos + 6n - c) % 6n : Nat)
      exec(cs, newPos)

def conv1(c: Char) -> Nat:
  match c:
    case 'r':
      0n
    case 'o':
      1n
    case 'y':
      2n
    case 'g':
      3n
    case 'b':
      4n
    case 'v':
      5n
    case _:
      0n

def conv(s: String) -> +List<Nat>:
  match s:
    case SNil{}:
      []
    case SCon{c, cs}:
      conv1(c) <> conv(cs)

def P.snd(acc_n: Pair(Array<U32>, U32)) -> U32:
  Pair.snd(Array<U32>, U32, acc_n)

def P.fst(acc_n: Pair(Array<U32>, U32)) -> Array<U32>:
  Pair.fst(Array<U32>, U32, acc_n)

def sumBy.go(
  prog: +List<Nat>,
  acc_n: Array<U32> & U32,
  index: U32
) -> Array<U32>:
  match prog:
    case Nil{}:
      match acc_n:
        case Tuple{acc, n}:
          acc[index] <- (n + 1 : U32)
    case Con{h, t}:
      match acc_n:
        case Tuple{acc, n}:
          acc[index] <- (n + 1 : U32)
          +index = U32.from_nat(h)
          sumBy.go(t, acc[index], index)

def sumBy(prog: +List<Nat>) -> Array<U32>:
  match prog:
    case Nil{}:
      [0 : U32 * 8n]
    case Con{+h, t}:
      acc = [0 : U32 * 8n]
      +index = U32.from_nat(h)
      sumBy.go(t, acc[index], index)

def A.show(a: Array<U32>) -> String:
  Array.show(U32, s => n => s ++ U32.show(n), a)

def prev(n: Nat) -> Nat:
  match n:
    case 0n:
      5n
    case 1n+p:
      p

def if(c: Bool, f: Unit -> U32, g: Unit -> U32) -> U32:
  match c:
    case False{}:
      g(Unit{})
    case True{}:
      f(Unit{})

def exec2.go(
  +nextColor: Nat,
  prog_nb: Array<U32> & U32,
  +pos: U32,
  +cost: U32
) -> U32:
  match nextColor:
    case 0n:
      match prog_nb:
        case Tuple{prog, +nb}:
          Bool.pick(
            U32,
            U32.is_eq(nb, 0),
            pos,
            (pos + cost + 6 * (nb - 1) : U32)
          )
    case 1n+nextNextColor:
      match prog_nb:
        case Tuple{prog, +nb}:
          +pos = Bool.pick(
            U32,
            U32.is_eq(nb, 0),
            pos,
            (pos + cost + 6 * (nb - 1) : U32)
          )
          exec2.go(
            nextNextColor,
            prog[U32.from_nat(nextColor)],
            pos,
            Bool.pick(
              U32,
              U32.is_eq(nb, 0),
              (cost - 1 : U32),
              5
            )
          )

def exec2(prog: Array<U32>) -> U32:
  exec2.go(5n, prog[0], 0, 6)

def main() -> IO(Unit):
  do IO<Unit>:
    IO.assert_nat(
      "part1, test1",
      exec(conv(D.test1), 0n), 11n
    )
    IO.assert_nat(
      "part1, test2",
      exec(conv(D.test2), 0n), 30n
    )
    IO.assert_nat(
      "part1, test3",
      exec(conv(D.test3), 0n), 35n
    )
    IO.assert_nat(
      "part1, data1",
      exec(conv(D.data1), 0n), 3645n
    )
    IO.print(A.show(sumBy(conv("rybryb"))))
    IO.assert_u32(
      "part2, rybryb"
      exec2(sumBy(conv("rybryb"))), 32
    )
    IO.assert_u32(
      "part2, vrvbvg",
      exec2(sumBy(conv("vrvbvg"))), 33
    )
    IO.assert_u32(
      "part2, groovyyoyo"
      exec2(sumBy(conv("groovyyoyo"))), 55
    )
    IO.assert_u32(
      "part2, roygbvroygbvroygbv",
      exec2(
        sumBy(conv("roygbvroygbvroygbv"))
      ), 103
    )
    IO.assert_u32(
      "part2, data1",
      exec2(sumBy(conv(D.data1))), 5887
    )
