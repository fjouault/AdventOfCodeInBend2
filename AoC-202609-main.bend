import Base
import Grid.bend as Grid
import AoC-202609-data.bend as D
import Point.bend as Point
import ./DNat.bend as DNat
import ./lib.bend as L
import ./debug.bend as Debug
import ./Set.bend as Set
import ./Maybe.bend as Maybe

def Grid()->Data:
  Grid.Grid

def DNat()->Data:
  DNat.DNat

def Point()->Data:
  Point.Point

def part_cost(c:Char)->Nat:
  match c:
    case '|':
      2n
    case '-':
      3n
    case 'F':
      5n
    case '7':
      7n
    case 'L':
      11n
    case 'J':
      13n
    case _:
      0n

def sub(a:Nat,b:Nat)->DNat:
  match a b:
    case 0n 0n:
      DNat.zero
    case 0n b:
      DNat.DNat{True{},b}
    case a 0n:
      DNat.DNat{False{},a}
    case 1n+ap 1n+bp:
      sub(ap,bp)

def MChar()->Data:
  Maybe<&2,Char>

def Maybe_filter(
  A: Data,
  f: A->Bool,
  m: Maybe<&2,A>
)->Maybe<&2,A>:
  match m:
    case None{}:
      None{}
    case Some{+value}:
      Bool.pick(
        Maybe<&2,A>,
        f(value),
        m,
        None{}
      )

def no_dot(c:MChar)->MChar:
  Maybe_filter(
    Char,
    c=>Bool.not(Char.is_eq(c,'.')),
    c
  )

def get_value.go(
  top: MChar,
  left: MChar,
  right: MChar,
  bottom: MChar
)->MChar:
  match top left right bottom:
    case None{} None{} Some{value} Some{value2}:
      Some{'F'}
    case None{} Some{left} None{} Some{bottom}:
      Some{'7'}
    case None{} Some{+left} Some{+right} None{}:
      Some{'-'}
    case Some{+top} None{} None{} Some{+bottom}:
      Some{'|'}
    case Some{value} None{} Some{value2} None{}:
      Some{'L'}
    case Some{value} Some{value2} None{} None{}:
      Some{'J'}
    # case Some{top} _ Some{+right} _:
    #   Bool.pick(
    #     MChar,
    #       (Char.is_eq(top,'F') || Char.is_eq(top,'7') || Char.is_eq(top,'|'))
    #     &&
    #       (Char.is_eq(right,'J') || Char.is_eq(right,'7') || Char.is_eq(right,'-')),
    #     Some{'L'}
    #     None{}
    #   )
    # case _ Some{left} _ Some{+bottom}:
    #   Bool.pick(
    #     MChar,
    #       (Char.is_eq(left,'F') || Char.is_eq(left,'L') )
    #     &&
    #       (Char.is_eq(bottom,'J') || Char.is_eq(bottom,'|')),
    #     Some{'7'}
    #     None{}
    #   )
    # case _ Some{+left} Some{+right} _:
    #   Bool.pick(
    #     MChar,
    #       (Char.is_eq(left,'F') || Char.is_eq(left,'L'))
    #     &&
    #       (Char.is_eq(right,'J') || Char.is_eq(right,'7') || Char.is_eq(right,'.')),
    #     Some{'-'}
    #     None{}
    #   )
    # case Some{+top} _ _ Some{+bottom}:
    #   Bool.pick(
    #     MChar,
    #       (Char.is_eq(top,'F') || Char.is_eq(top,'7'))
    #     &&
    #       (Char.is_eq(bottom,'J') || Char.is_eq(bottom,'L') || Char.is_eq(bottom,'.') || Char.is_eq(bottom,'|')),
    #     Some{'|'}
    #     None{}
    #   )
    case _ _ _ _:
      None{}

def get_value(
  +top: MChar,
  +left: MChar,
  +right: MChar,
  +bottom: MChar
)->MChar:
  Maybe.or_else(
    &2,Char,
    get_value.go(top,left,right,bottom)
    _=>get_value.go(
      no_dot(top),
      no_dot(left),
      no_dot(right),
      no_dot(bottom)
    )
  )

def nokTop()->Set:
  Set.from_list([
    "-","L","J","#"
  ])

def nokLeft()->Set:
  Set.from_list([
    "|","7","J","#"
  ])
def nokRight()->Set:
  Set.from_list([
    "|","F","L","#"
  ])
def nokBottom()->Set:
  Set.from_list([
    "-","7","F","#"
  ])

def get_cell(
  grid:Grid,
  p:Point,
  dx:DNat,
  dy:DNat,
  nok:Set
)->MChar:
  Maybe_filter(
    Char,
    c=>Bool.not(Set.has2(nok,Char.show(c))),
    Grid.relative_get(grid,p,dx,dy)
  )

def repairCell(
  grid: Grid,
  x: Nat,
  y: Nat,
  c: Char,
  acc: Grid
)->Grid:
  +acc = acc
  L.If(
    Grid
    Char.is_eq(c,'.')
    _=>
      +grid = grid
      +x = x
      +y = y
      +p = Point.new(x,y)
      +top = get_cell(grid,p,DNat.zero,DNat.mone,nokTop)
      +left = get_cell(grid,p,DNat.mone,DNat.zero,nokLeft)
      +right = get_cell(grid,p,DNat.one,DNat.zero,nokRight)
      +bottom = get_cell(grid,p,DNat.zero,DNat.one,nokBottom)
      # Debug.trace(Grid,Point.show(p)++List.show(
      #   &2,MChar,
      #   Maybe.show(&2,Char,Char.show),
      #   [top,left,right,bottom]
      # ),
        Maybe.default(
          &2,Grid,
          Maybe.map(
            &2,Char,Grid,
            value=>Grid.set(acc,p,value),
            get_value(
              top,left,right,bottom
            )
          ),
          acc
        )
      # )
    _=>acc
  )

def repair_step(grid: Grid)->Grid:
  +grid = grid
  Grid.traverse(
    Grid,
    repairCell,
    grid,
    grid
  )

def repair.go(n:Nat,grid:Grid)->Grid:
  match n:
    case 0n:
      grid
    case 1n+p:
      repair.go(p,repair_step(grid))

def repair(grid:Grid)->Grid:
  repair.go(41n,grid)

def complete(grid:Grid)->Grid:
  grid

def main()->IO(Unit):
  +test1b: Maybe<&2,Grid> = Grid.from_string(D.test1b)
  +test1mr: Maybe<&2,Grid> = Maybe.map(
    &2,Grid,Grid,
    repair,
    test1b
  )
  +test1mc: Maybe<&2,Grid> = Maybe.map(
    &2,Grid,Grid,
    complete,
    test1mr
  )
  +test1r: Maybe<&2,Grid> = Grid.from_string(D.test1r)
  +test1c: Maybe<&2,Grid> = Grid.from_string(D.test1c)
  +test2: Maybe<&2,Grid> = Grid.from_string(D.test2)
  +test3b: Maybe<&2,Grid> = Grid.from_string(D.test3b)
  +test3mr: Maybe<&2,Grid> = Maybe.map(
    &2,Grid,Grid,
    repair,
    test3b
  )
  +test3mc: Maybe<&2,Grid> = Maybe.map(
    &2,Grid,Grid,
    complete,
    test3mr
  )
  +test3r: Maybe<&2,Grid> = Grid.from_string(D.test3r)
  +test3c: Maybe<&2,Grid> = Grid.from_string(D.test3c)

  +data1b: Maybe<&2,Grid> = Grid.from_string(D.data1b)
  +data1mr: Maybe<&2,Grid> = Maybe.map(
    &2,Grid,Grid,
    repair,
    data1b
  )
  do IO<Unit>:
    IO.print(Grid.show2(
        test3b
    ))
    IO.print("-----------")
    IO.print(Grid.show2(
      test3mr
    ))
    IO.print("-----------")
    IO.print(Grid.show2(
        test3r
    ))

    IO.print(Maybe.show(
      &2,Nat,Nat.show,
      Maybe.map(
        &2,Grid,Nat,
        grid=>Grid.traverse(
          Nat,
          grid=>x=>y=>c=>acc=>
            ((acc + part_cost(c) * (1n + y + x * 1000n)):Nat),
          grid,
          0n
        ),
        data1mr
      )
    ))