# https://adventofcode.com/2026/day/3

import Base
import ./AoC-202603-data.bend as D
import ./AoC-202601-main.bend as M1
import ./debug.bend as Debug
import ./String.bend as String
import ./lib.bend as L
import ./List.bend as List
import ./Grid.bend as Grid
import ./Point.bend as Point
import ./IO.bend as IO

def debug()->Bool:
  False{}

def Grid()->Data:
  Grid.Grid

def Point()->Data:
  Point.Point

# def For?(~A:Data,~f:Nat->A,+low:Nat,+high:Nat)->+List<A>:
#   If(
#     +List<A>,
#     Nat.is_le(low,high),
#     _=>f(low)<>For(A,f,1n+low,high)
#     _=>[]
#   )
def corners(x: Nat, y: Nat, +i: Nat, +j: Nat) -> +List<Point>:
  [
    Point.new(i, y),
    Point.new(i, j),
    Point.new(x, j)
  ]

type Range is Data:
  Range{lower: Nat, upper: Nat}

def downRightCorners(grid: Grid, point: Point) -> +List<+List<Point>>:
  match grid point:
    case Grid.Grid{cells, width, height} Point.Point{x, y}:
      []

def Maybe.is_eq(
  -a: Quant,
  -A: Kind(a),
  A.is_eq: A -> A -> Bool,
  m1: Maybe<a, A>,
  m2: Maybe<a, A>
) -> Bool:
  match m1 m2:
    case None{} None{}:
      True{}
    case None{} Some{value}:
      False{}
    case Some{value} None{}:
      False{}
    case Some{value} Some{value2}:
      A.is_eq(value, value2)

def Grid_is_full(grid: Grid, x: Nat, y: Nat) -> Bool:
  Maybe.is_eq(
    &2,
    Char,
    Char.is_eq,
    Grid.get(Some{grid}, Point.Point{x, y}),
    Some{'#'}
  )

def Grid_countRectangles.cells(+grid: Grid, +x1: Nat, +y1: Nat, +x2: Nat, +y2: Nat, +acc: Nat) -> Nat:
  match x1:
    case 0n:
      acc
    case 1n+x11:
      acc = L.If(
        Nat,
        (Grid_is_full(grid, x11, y1) && Grid_is_full(grid, x11, y2)) && Grid_is_full(grid, x2, y1),
        _ => Debug.ctrace(
          Nat,
          debug,
          _=>Nat.show(x11) ++ "," ++ Nat.show(y1) ++ "," ++ Nat.show(x2) ++ "," ++ Nat.show(y2),
          1n+acc
        ),
        _ => acc
      )
      Grid_countRectangles.cells(grid, x11, y1, x2, y2, acc)

def Grid_countRectangles(+grid: Grid, +x1: Nat, y1: Nat, +x2: Nat, +y2: Nat, +acc: Nat) -> Nat:
  match y1:
    case 0n:
      acc
    case 1n++y11:
      Grid_countRectangles(
        grid,
        x1,
        y11,
        x2,
        y2,
        Grid_countRectangles.cells(grid, x1, y11, x2, y2, acc)
      )

def Grid_countSquares(+grid: Grid, +x1: Nat, +y1: Nat, +x2: Nat, +y2: Nat, +acc: Nat, +delta: Nat) -> Nat:
  match x1 y1:
    case 0n _:
      acc
    case _ 0n:
      acc
    case 1n++x1 1n+y1:
      acc = L.If(
        Nat,
        ((((y1 >= delta : Nat) && (y2 >= delta : Nat)) && Grid_is_full(grid, (x1 + delta : Nat), (y1 - delta : Nat))) && Grid_is_full(grid, x1, (y2 - delta : Nat))) && Grid_is_full(grid, (x2 + delta : Nat), y1),
        _ => Debug.ctrace(
          Nat,
          debug,
          _=>Nat.show(x1) ++ "," ++ Nat.show(y1) ++ "," ++ Nat.show(x2) ++ "," ++ Nat.show(y2) ++ "," ++ Nat.show(delta),
          1n+acc
        ),
        _ => acc
      )
      Grid_countSquares(grid, x1, y1, x2, y2, acc, delta)

def Grid_traverse.cells(grid: Grid, col: Nat, +row: Nat, +acc: Nat, +delta: Nat) -> Nat:
  match grid col:
    case Grid.Grid{+cells, +width, +height} 0n:
      acc
    case Grid.Grid{+cells, +width, +height} 1n++col1:
      acc = L.If(
        Nat,
        Grid_is_full(grid, col1, row),
        _ => Grid_countSquares(grid, col1, row, col1, row, acc, delta),
        _ => acc
      )
      Grid_traverse.cells(grid, col1, row, acc, delta)

def Grid_traverse.rows(grid: Grid, row: Nat, acc: Nat, +delta: Nat) -> Nat:
  match grid row:
    case Grid.Grid{+cells, +width, +height} 0n:
      acc
    case Grid.Grid{+cells, +width, +height} 1n++row1:
      Grid_traverse.rows(
        grid,
        row1,
        Grid_traverse.cells(grid, width, row1, acc, delta),
        delta
      )

def Grid_traverse(delta: Nat, grid: Grid) -> Nat:
  match grid:
    case Grid.Grid{cells, width, +height}:
      Grid_traverse.rows(grid, height, 0n, delta)

def Grid_traverse.rot.go(+grid: Grid, delta: Nat, acc: Nat) -> Nat:
  match delta:
    case 0n:
      (acc + Grid_traverse(delta, grid) : Nat)
    case 1n++p:
      Grid_traverse.rot.go(
        grid,
        p,
        (acc + Grid_traverse(delta, grid) : Nat)
      )

def Grid_traverse.rot(grid: Grid) -> Nat:
  match grid:
    case Grid.Grid{data, +width, height}:
      Grid_traverse.rot.go(grid, width, 0n)

def exec1(s: String) -> Maybe<&2, Nat>:
  do Maybe<&2, Nat>:
    grid : Grid <- Grid.from_string(s)
    return Grid_traverse(0n, grid)

def exec2(s: String) -> Maybe<&2, Nat>:
  do Maybe<&2, Nat>:
    grid : Grid <- Grid.from_string(s)
    return Grid_traverse.rot(grid)

def main() -> IO(Unit):
  # +grid4 = Grid.from_string(D.test4)
  # +grid12 = Grid.from_string(D.test12)
  # +grid2 = Grid.from_string(D.data1)
  # +grid13 = Grid.from_string(D.test13)
  # +grid14 = Grid.from_string(D.test14)
  # +grid15 = Grid.from_string(D.test15)
  # +grid18 = Grid.from_string(D.test18)
  do IO<Unit>:
    IO.assert_mnat(
      "part1, test4",
      exec1(D.test4), Some{1n}
    )
    IO.assert_mnat(
      "part1, data1"
      exec1(D.data1), Some{264n}
    )
    IO.assert_mnat(
      "part2, test12",
      exec2(D.test12), Some{1n}
    )
    IO.assert_mnat(
      "part2, data1"
      exec2(D.data1), Some{941n}
    )
