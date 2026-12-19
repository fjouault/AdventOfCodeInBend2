import Base
import ./List.bend as List
import ./String.bend as String
import ./Point.bend as Point
import ./DNat.bend as DNat
import ./lib.bend as L
import ./Point.bend as Point2
import ./Maybe.bend as Maybe
import ./MyResult.bend as MyResult

def Point()->Data:
  Point.Point

def MPoint()->Data:
  Maybe<&2,Point>

def DNat()->Data:
  DNat.DNat

def MyResult(
  -a: Quant, -A: Kind(a)
)->Kind(a):
  MyResult.MyResult(a,A)

type Grid is Data:
  Grid{
    cells: +List<+List<Char>>,
    width: Nat,
    height: Nat
  }

def from_string(s: String) -> Maybe<&2, Grid>:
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

def parse(+s: String)->MyResult(&2,Grid):
  Maybe.ok_or(
    &2,&2,String,Grid,
    from_string(s),
    "error parsing grid from: "++s
  )

def show(mgrid: Maybe<&2, Grid>) -> String:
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

def show2(mgrid: Maybe<&2, Grid>) -> String:
  match mgrid:
    case None{}:
      show(None{})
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

def get(mgrid: Maybe<&2, Grid>, point: Point) -> Maybe<&2, Char>:
  match mgrid:
    case Some{Grid{cells, width, height}}:
      match point:
        case Point.Point{x, y}:
          do Maybe<&2, Char>:
            row : +List<Char> <- List.get(&2, +List<Char>, cells, y)
            List.get(&2, Char, row, x)
    case None{}:
      None{}

def set(gris: Grid, point: Point, v: Char)->Grid:
  match gris point:
    case Grid{+cells, width, height} Point2.Point{x, +y}:
      Grid{
        List.set(
          &2,+List<Char>,cells,y,
          List.set(
            &2,Char,
            Maybe.default(
              &2,+List<Char>,List.get(
                &2,+List<Char>,cells,y
              ),[]
            ),x,v
          )
        ),
        width, height
      }

def relative_get(
  grid: Grid,
  +point: Point,
  +dx: DNat,
  +dy: DNat
) -> Maybe<&2, Char>:
  match grid point:
    case Grid{cells, width, height} Point.Point{x, y}:
      L.If(
        Maybe<&2,Char>
        (
          Nat.is_eq(x, 0n) && DNat.is_lt(dx,DNat.zero)
        ) || (
          Nat.is_eq(y, 0n) && DNat.is_lt(dy,DNat.zero)
        )
        _=>None{}
        _=>get(Some{grid},Point.plus(point,dx,dy))
      )

def traverse.cols(
  ~A: Data,
  ~f: Grid->Nat->Nat->Char->A->A,
  +grid: Grid,
  cells: +List<Char>,
  +x: Nat,
  +y: Nat,
  +acc: A
)->A:
  match cells:
    case []:
      acc
    case h <> t:
      traverse.cols(
        A,f,grid,t,1n+x,y,
        f(grid,x,y,h,acc)
      )

def traverse.rows(
  ~A: Data,
  ~f: Grid->Nat->Nat->Char->A->A,
  +grid: Grid,
  rows: +List<+List<Char>>,
  +y: Nat,
  acc:A
)->A:
  match rows:
    case []:
      acc
    case h <> t:
      traverse.rows(
        A,f,grid,t,1n+y,traverse.cols(
          A,f,grid,h,0n,y,acc
        )
      )

def traverse(
  ~A: Data,
  ~f: @grid:Grid->@x:Nat->@y:Nat->@c:Char->@acc:A->A,
  +self: Grid,
  x: A
)->A:
  match self:
    case Grid{cells, width, height}:
      traverse.rows(A,f,self,cells,0n,x)

def List_is_eq(
  ~a:Quant,
  ~A: Kind(a),
  ~A.is_eq: A->A->Bool,
  xs: List<a,A>,
  ys: List<a,A>
)->Bool:
  match xs ys:
    case h <> t h2 <> t2:
      A.is_eq(h,h2) && List_is_eq(a,A,A.is_eq,t,t2)
    case [] Nil{}:
      True{}
    case _ _:
      False{}
    

def eq(a: Grid, b: Grid)->Bool:
  match a b:
    case Grid{cells, width, height} Grid{cells2, width2, height2}:
        Nat.is_eq(width,width2)
      &&
        Nat.is_eq(height, height2)
      &&
        List_is_eq(
          &2,+List<Char>,
          List_is_eq(&2, Char, Char.is_eq)
          cells,cells2
        )

def find_first(~f:Char->Bool,self:Grid)->MPoint:
  traverse(
    MPoint,
    grid=>x=>y=>c=>acc=>Maybe.or(
      &2,Point,acc,
      Maybe.map(
        &2,Char,Point,_=>Point.new(x,y),
        Maybe.filter(
          Char,f,
          get(Some{grid},Point.new(x,y))
        )
      )
    ),
    self,
    None{}
  )

def find_all(~f:Char->Bool,self:Grid)->Point.s:
  traverse(
    Point.s,
    grid=>x=>y=>c=>+acc=>Maybe.default(
      &2,Point.s,
      Maybe.map(
        &2,Char,Point.s,_=>Point.new(x,y)<>acc,
        Maybe.filter(
          Char,f,
          get(Some{grid},Point.new(x,y))
        )
      ),
      acc
    ),
    self,
    []
  )

def traverse_with.cells(
  ~E: Data, ~A: Data,
  ~f: @e:E->@grid:Grid->@x:Nat->@y:Nat
    ->@c:Char->@acc:A->A,
  +grid: Grid,
  +self: +List<Char>, +x: Nat, +y: Nat,
  +acc: A, +e: E
)->A:
  match self:
    case []:
      acc
    case h <> t:
      traverse_with.cells(
        E, A, f, grid, t, 1n+x, y,
        f(e, grid, x, y, h, acc), e
      )

def traverse_with.rows(
  ~E: Data, ~A: Data,
  ~f: @e:E->@grid:Grid->@x:Nat->@y:Nat
    ->@c:Char->@acc:A->A,
  +grid: Grid,
  +self: +List<+List<Char>>, +y: Nat,
  acc: A, +e: E
)->A:
  match self:
    case []:
      acc
    case h <> t:
      traverse_with.rows(
        E, A, f, grid, t, 1n+y,
        traverse_with.cells(
          E, A, f, grid, h, 0n, y, acc, e
        ), e
      )

def traverse_with(
  ~E: Data, ~A: Data,
  ~f: @e:E->@grid:Grid->@x:Nat->@y:Nat
    ->@c:Char->@acc:A->A,
  +self: Grid, acc: A, e: E
)->A:
  match self:
    case Grid{cells, width, height}:
      traverse_with.rows(
        E, A, f, self, cells, 0n, acc, e
      )

def map_with.cells(
  ~E: Data,
  ~f: @e:E->@grid:Grid->@x:Nat->@y:Nat
    ->@c:Char->Char,
  +grid: Grid,
  +self: +List<Char>, +x: Nat, +y: Nat,
  +e: E, acc: +List<Char>
)->+List<Char>:
  match self:
    case []:
      acc
    case h <> t:
      map_with.cells(
        E, f, grid, t, 1n+x, y, e
        f(e, grid, x, y, h)<>acc
      )

def map_with.rows(
  ~E: Data,
  ~f: @e:E->@grid:Grid->@x:Nat->@y:Nat
    ->@c:Char->Char,
  +grid: Grid,
  +self: +List<+List<Char>>, +y: Nat,
  +e: E, acc: +List<+List<Char>>
)->+List<+List<Char>>:
  match self:
    case []:
      acc
    case h <> t:
      map_with.rows(
        E, f, grid, t, 1n+y, e,
        map_with.cells(
          E, f, grid, h, 0n, y, e, []
        )<>acc
      )

def map_with(
  ~E: Data,
  ~f: @e:E->@grid:Grid->@x:Nat->@y:Nat
    ->@c:Char->Char,
  +self: Grid, e: E
)->Grid:
  match self:
    case Grid{cells, width, height}:
      Grid{
        map_with.rows(
          E, f, self, cells, 0n, e, []
        ),
        width, height
      }