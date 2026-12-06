# https://adventofcode.com/2026/day/3

import Base
import ./AoC-202603-data.bend as D
import ./AoC-202601-main.bend as M1
import ./debug.bend as Debug
import ./String.bend as String
import ./lib.bend as L
import ./List.bend as List

type Grid is Data:
  Grid{
    cells: +List<+List<Char>>,
    width: Nat,
    height: Nat
  }

def Grid.from_string(s: String) -> Maybe<&2, Grid>:
  +cells = List.map2(
    String,
    +List<Char>,
    String.to_list,
    String.tcsplit(s, '\n')
  )
  do Maybe<&2, Grid>:
    firstRow : +List<Char> <- List.head(&2, +List<Char>, cells)
    return Grid{
      cells,
      List.length(&2, Char, firstRow),
      List.length(&2, +List<Char>, cells)
    }

def Grid.show(mgrid: Maybe<&2, Grid>) -> String:
  match mgrid:
    case Some{Grid{cells, width, height}}:
      "(" ++ Nat.show(width) ++ "x" ++ Nat.show(height) ++ ")\n" ++ List.show(
        &2,
        +List<Char>,
        List.tcshow(&2, Char, Char.show),
        cells
      )
    case None{}:
      "unparsed grid"

def Grid.show2(mgrid: Maybe<&2, Grid>) -> String:
  match mgrid:
    case None{}:
      Grid.show(None{})
    case Some{Grid{cells, width, height}}:
      String.join(
        List.map2(
          +List<Char>,
          String,
          xs => String.join(
            List.map2(
              Char,
              String,
              Char.show,
              xs
            ),
            ""
          ),
          cells
        ),
        "\n"
      )

type Point is Data:
  Point{x: Nat, y: Nat}

def Grid.get(mgrid: Maybe<&2, Grid>, point: Point) -> Maybe<&2, Char>:
  match mgrid:
    case Some{Grid{cells, width, height}}:
      match point:
        case Point{x, y}:
          do Maybe<&2, Char>:
            row : +List<Char> <- List.get(&2, +List<Char>, cells, y)
            List.get(&2, Char, row, x)
    case None{}:
      None{}

# def For?(~A:Data,~f:Nat->A,+low:Nat,+high:Nat)->+List<A>:
#   If(
#     +List<A>,
#     Nat.is_le(low,high),
#     _=>f(low)<>For(A,f,1n+low,high)
#     _=>[]
#   )
def corners(x: Nat, y: Nat, +i: Nat, +j: Nat) -> +List<Point>:
  [
    Point{i, y},
    Point{i, j},
    Point{x, j}
  ]

type Range is Data:
  Range{lower: Nat, upper: Nat}

def downRightCorners(grid: Grid, point: Point) -> +List<+List<Point>>:
  match grid point:
    case Grid{cells, width, height} Point{x, y}:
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

def Grid.is_full(grid: Grid, x: Nat, y: Nat) -> Bool:
  Maybe.is_eq(
    &2,
    Char,
    Char.is_eq,
    Grid.get(Some{grid}, Point{x, y}),
    Some{'#'}
  )

def Grid.countRectangles.cells(+grid: Grid, +x1: Nat, +y1: Nat, +x2: Nat, +y2: Nat, +acc: Nat) -> Nat:
  match x1:
    case 0n:
      acc
    case 1n+x11:
      acc = L.If(
        Nat,
        (Grid.is_full(grid, x11, y1) && Grid.is_full(grid, x11, y2)) && Grid.is_full(grid, x2, y1),
        _ => Debug.trace(
          Nat,
          Nat.show(x11) ++ "," ++ Nat.show(y1) ++ "," ++ Nat.show(x2) ++ "," ++ Nat.show(y2),
          1n+acc
        ),
        _ => acc
      )
      Grid.countRectangles.cells(grid, x11, y1, x2, y2, acc)

def Grid.countRectangles(+grid: Grid, +x1: Nat, y1: Nat, +x2: Nat, +y2: Nat, +acc: Nat) -> Nat:
  match y1:
    case 0n:
      acc
    case 1n++y11:
      Grid.countRectangles(
        grid,
        x1,
        y11,
        x2,
        y2,
        Grid.countRectangles.cells(grid, x1, y11, x2, y2, acc)
      )

def Grid.countSquares(+grid: Grid, +x1: Nat, +y1: Nat, +x2: Nat, +y2: Nat, +acc: Nat, +delta: Nat) -> Nat:
  match x1 y1:
    case 0n _:
      acc
    case _ 0n:
      acc
    case 1n++x1 1n+y1:
      acc = L.If(
        Nat,
        ((((y1 >= delta : Nat) && (y2 >= delta : Nat)) && Grid.is_full(grid, (x1 + delta : Nat), (y1 - delta : Nat))) && Grid.is_full(grid, x1, (y2 - delta : Nat))) && Grid.is_full(grid, (x2 + delta : Nat), y1),
        _ => Debug.trace(
          Nat,
          Nat.show(x1) ++ "," ++ Nat.show(y1) ++ "," ++ Nat.show(x2) ++ "," ++ Nat.show(y2) ++ "," ++ Nat.show(delta),
          1n+acc
        ),
        _ => acc
      )
      Grid.countSquares(grid, x1, y1, x2, y2, acc, delta)

def Grid.traverse.cells(grid: Grid, col: Nat, +row: Nat, +acc: Nat, +delta: Nat) -> Nat:
  match grid col:
    case Grid{+cells, +width, +height} 0n:
      acc
    case Grid{+cells, +width, +height} 1n++col1:
      acc = L.If(
        Nat,
        Grid.is_full(grid, col1, row),
        _ => Grid.countSquares(grid, col1, row, col1, row, acc, delta),
        _ => acc
      )
      Grid.traverse.cells(grid, col1, row, acc, delta)

def Grid.traverse.rows(grid: Grid, row: Nat, acc: Nat, +delta: Nat) -> Nat:
  match grid row:
    case Grid{+cells, +width, +height} 0n:
      acc
    case Grid{+cells, +width, +height} 1n++row1:
      Grid.traverse.rows(
        grid,
        row1,
        Grid.traverse.cells(grid, width, row1, acc, delta),
        delta
      )

def Grid.traverse(delta: Nat, grid: Grid) -> Nat:
  match grid:
    case Grid{cells, width, +height}:
      Grid.traverse.rows(grid, height, 0n, delta)

def Grid.traverse.rot.go(+grid: Grid, delta: Nat, acc: Nat) -> Nat:
  match delta:
    case 0n:
      (acc + Grid.traverse(delta, grid) : Nat)
    case 1n++p:
      Grid.traverse.rot.go(
        grid,
        p,
        (acc + Grid.traverse(delta, grid) : Nat)
      )

def Grid.traverse.rot(grid: Grid) -> Nat:
  match grid:
    case Grid{data, +width, height}:
      Grid.traverse.rot.go(grid, width, 0n)

def exec1(s: String) -> Maybe<&2, Nat>:
  do Maybe<&2, Nat>:
    grid : Grid <- Grid.from_string(s)
    return Grid.traverse(0n, grid)

def exec2(s: String) -> Maybe<&2, Nat>:
  do Maybe<&2, Nat>:
    grid : Grid <- Grid.from_string(s)
    return Grid.traverse.rot(grid)

def main() -> IO(Unit):
  +grid4 = Grid.from_string(D.test4)
  +grid12 = Grid.from_string(D.test12)
  +grid2 = Grid.from_string(D.data1)
  +grid13 = Grid.from_string(D.test13)
  +grid14 = Grid.from_string(D.test14)
  +grid15 = Grid.from_string(D.test15)
  +grid18 = Grid.from_string(D.test18)
  do IO<Unit>:
    IO.print(Maybe.show(
      &2,
      Nat,
      Nat.show,
      exec2(D.data1)
    ))
