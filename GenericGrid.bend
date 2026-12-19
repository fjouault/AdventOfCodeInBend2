import Base
import ./List.bend as List
import ./String.bend as String
import ./Point.bend as Point
import ./DNat.bend as DNat
import ./lib.bend as L
import ./Point.bend as Point2
import ./Maybe.bend as Maybe
import ./MyResult.bend as MyResult
import ./Pair2.bend as Pair2
import ./Fin.bend as Fin
import ./Vec.bend as Vec

#import bend-lawful-stdlib@0.1.0.0/src/vec.bend as Vec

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

def Fin(n: Nat)->Data:
  Fin.Fin(n)

def Vec(-A: Data, n: Nat)->Data:
  Vec.Vec(A, n)

type Grid<-A: Data> is Data:
  Grid{
    width: Nat, height: Nat,
    cells: Vec(Vec(A, width), height)
  }

def replicate(
  -A: Data, +width: Nat, +height: Nat, x: A
)->Grid<A>:
  Grid{
    width, height,
    Vec.replicate(
      Vec(A, width), height, 
      Vec.replicate(A, width, x)
    )
  }

def Grid.width(
  -A: Data, grid: Grid<A>
)->Nat:
  match grid:
    case Grid{width, height, cells}:
      width

def Grid.height(
  -A: Data, grid: Grid<A>
)->Nat:
  match grid:
    case Grid{width, height, cells}:
      height

def parse.go.ret(-A: Data)->Data:
  Sigma<&2, &2, Nat, width=>
    Sigma<&2, &2, Nat, height=>
      Vec(Vec(A, width), height)>>

def parse.go.ret.width(
  -A: Data, self: parse.go.ret(A)
)->Nat:
  match self:
    case Tuple{fst, snd}:
      fst

def parse.go.ret.height(
  -A: Data, self: parse.go.ret(A)
)->Nat:
  match self:
    case Tuple{_, Tuple{fst, snd}}:
      fst

def parse.go.ret.cells(
  -A: Data, self: parse.go.ret(A)
)->Vec(Vec(A, parse.go.ret.width(A,self)), parse.go.ret.height(A, self)):
  match self:
    case Tuple{_, Tuple{fst, snd}}:
      snd

def parse.go(
  -A: Data,
  cells: +List<+List<A>>
  +width: Nat,
  height: Nat,
)-> MyResult(&2, Vec(Vec(A, width), height)):
  match cells height:
    case [] 0n:
      Done{Unit{}}
    case +h <> t 1n+height:
      do MyResult<&2, Vec(Vec(A, width), 1n+height)>:
        h: Vec(A, width) <- Maybe.ok_or(
          &2,&2,String,Vec(A, width),
          Vec.vec_of_list(A, width, h),
          "error: expected row with length "++
          Nat.show(width)++" but found length "++
          Nat.show(List.length(&2,A,h))
        )
        t: Vec(Vec(A, width), height) <- parse.go(
         A, t, width, height
        )
        return (h, t)
    case _ _:
      Fail{"error: wrong height"}

def parse(
  ~A: Data,
  A.parse: String->MyResult(&2,A,)
  s: String
)->MyResult(&2,Grid<A>):
  +cells = List.map2(
    String,
    +List<String>,
    s=>String.tcsplit(s, ','),
    String.tcsplit(s, '\n')
  )
  do MyResult<&2, Grid<A>>:
    +cells: +List<+List<A>> <- MyResult.s.map2(
      +List<String>,+List<A>,
      MyResult.s.map2(
        String,A,A.parse
      ),
      cells
    )
    firstRow : +List<A> <- Maybe.ok_or(
      &2, &2, String, +List<A>,
      List.head(&2, +List<A>, cells)
      ""
    )
    +width: Nat = List.length(&2, A, firstRow)
    +height: Nat = List.length(&2, +List<A>, cells)
    +cells: Vec(Vec(A, width), height) <- parse.go(A, cells, width, height)
    return Grid{
      width, height,
      cells
    }

# def parsez(+s: String)->MyResult(&2,Grid):
#   Maybe.ok_or(
#     &2,&2,String,Grid,
#     from_string(s),
#     "error parsing grid from: "++s
#   )

def show_bad(
  ~A: Data, ~A.show: A->String,
  self: Grid<A>
) -> String:
  match self:
    case Grid{width, +height, cells}:
      "(" ++ Nat.show(width) ++ "x" ++
      Nat.show(height) ++ ")\n" ++
      Vec.show(
        Vec(A, width),
        Vec.show(A, A.show, width),
        height,
        cells
      )

def show_bad2(
  ~A: Data, ~A.show: A->String,
  self: Grid<A>
) -> String:
  match self:
    case Grid{width, +height, cells}:
      List.show(
        &2, +List<A>,
        List.show(&2, A, A.show),
        List.map2(
          Vec(A, width), +List<A>,
          Vec.to_list(A, width),
          Vec.to_list(
            Vec(A, width), height, cells
          )
        )
      )

def to_list.go(
  ~A: Data,
  +width: Nat, n: Nat,
  cells: Vec(Vec(A, width), n)
)->+List<+List<A>>:
  match n:
    case 0n:
      []
    case 1n+p:
      match cells:
        case Tuple{h, t}:
          Vec.to_list(
            A, width, h
          )<>to_list.go(A, width, p, t)

def to_list(
  ~A: Data, self: Grid<A>
) -> +List<+List<A>>:
  match self:
    case Grid{width, +height, cells}:
      to_list.go(
        A, width, height, cells
      )

def show(
  ~A: Data, ~A.show: A->String,
  self: Grid<A>
) -> String:
  match self:
    case Grid{+width, +height, cells}:
      "(" ++ Nat.show(width) ++ "x" ++
      Nat.show(height) ++ ")\n" ++
      List.show(
        &2, +List<A>,
        List.show(&2, A, A.show),
        to_list(A, self)
      )

def main()->IO(Unit):
  IO.print(show(
    Nat,Nat.show,
    replicate(Nat, 5n, 5n, 1n)
  ))
# def show2(mgrid: Maybe<&2, Grid>) -> String:
#   match mgrid:
#     case None{}:
#       show(None{})
#     case Some{Grid{cells, width, height}}:
#       String.join(
#         List.map2(
#           +List<Char>,
#           String,
#           xs => String.join(
#             List.map2(
#               Char,
#               String,
#               Char.show,
#               xs
#             ),
#             ""
#           ),
#           cells
#         ),
#         "\n"
#       )

def get(
  -A: Data, grid: Grid<A>,
  #x: Fin(Grid.width(A, grid)),
  #y: Fin(Grid.height(A, grid))
  point: Fin.Point<
    Grid.width(A, grid),
    Grid.height(A, grid)>
) -> A:
  match grid point:
    case Grid{width, height, cells}
         Fin.Point{x, y}:
      row : Vec(A, width) =
        Vec.get(Vec(A, width), height, cells, y)
      Vec.get(A, width, row, x)

def set(
  -A: Data, grid: Grid<A>,
  x: Fin(Grid.width(A, grid)),
  +y: Fin(Grid.height(A, grid)),
  v: A
)->Grid<A>:
  match grid:
    case Grid{+width, +height, +cells}:
      Grid{
        width, height,
        Vec.set(
          Vec(A, width), height,
          cells,y,
          Vec.set(
            A, width,
            Vec.get(
              Vec(A, width), height, 
              cells, y
            ), x, v
          )
        )
      }

# def relative_get(
#   grid: Grid,
#   +point: Point,
#   +dx: DNat,
#   +dy: DNat
# ) -> Maybe<&2, Char>:
#   match grid point:
#     case Grid{cells, width, height} Point.Point{x, y}:
#       L.If(
#         Maybe<&2,Char>
#         (
#           Nat.is_eq(x, 0n) && DNat.is_lt(dx,DNat.zero)
#         ) || (
#           Nat.is_eq(y, 0n) && DNat.is_lt(dy,DNat.zero)
#         )
#         _=>None{}
#         _=>get(Some{grid},Point.plus(point,dx,dy))
#       )

def traverse.cols(
  ~A: Data, ~B: Data,
  ~f: @grid:Grid<A>
    ->@x:Fin(Grid.width(A, grid))
    ->@y:Fin(Grid.height(A, grid))
    ->@v:A->@acc:B->B,
  +grid: Grid<A>,
  rw: Nat, rh: Nat,
  cells: Vec(A, rw),
  +x: Fin(Grid.width(A,grid)),
  +y: Fin(Grid.height(A,grid)),
  +acc: B
)->B:
  match grid:
    case Grid{width, height, _}:
      match rw:
        case 0n:
          acc
        case 1n+p:
          match cells:
            case Tuple{h,t}:
              traverse.cols(
                A,B,f,grid,p,rh,t,
                Maybe.default(
                  &2, Fin.Fin(width),
                  Fin.from_nat(
                    width,
                    1n+Fin.to_nat(width, x)
                  ), x
                ),y,
                f(grid,x,y,h,acc)
              )

def traverse.rows(
  ~A: Data, ~B: Data,
  ~f: @grid:Grid<A>
    ->@x:Fin(Grid.width(A, grid))
    ->@y:Fin(Grid.height(A, grid))
    ->@v:A->@acc:B->B,
  +grid: Grid<A>,
  +rw: Nat, rh: Nat,
  rows: Vec(Vec(A, rw), rh),
  +y: Fin(Grid.height(A, grid)),
  acc:B
)->B:
  match grid:
    case Grid{width, height, cells}:
      match width:
        case 0n:
          acc
        case 1n+_:
          match rh:
            case 0n:
              acc
            case 1n++p:
              match rows:
                case Tuple{h, t}:
                  traverse.rows(
                    A,B,f,grid,rw,p,t,
                    Maybe.default(
                      &2, Fin.Fin(height),
                      Fin.from_nat(
                        height,
                        1n+Fin.to_nat(height, y)
                      ), y
                    ),
                    traverse.cols(
                      A,B,f,grid,rw,rh,h,Fin.FZero{},y,acc
                    )
                  )

def traverse(
  ~A: Data, ~B: Data,
  ~f: @grid:Grid<A>
    ->@x:Fin(Grid.width(A, grid))
    ->@y:Fin(Grid.height(A, grid))
    ->@v:A->@acc:B->B,
  +self: Grid<A>,
  acc: B
)->B:
  match self:
    case Grid{width, height, cells}:
      match height:
        case 0n:
          acc
        case 1n+_:
          traverse.rows(
            A,B,f,self,width,height,cells,
            Fin.FZero{},acc
          )

# x : Fin(b) seen as a Fin(a), given a == b
def cast(-a: Nat, -b: Nat, e: {a == b : Nat}, x: Fin.Fin(b)) -> Fin.Fin(a):
  %Equal.sym(Nat, a, b, e) : Fin.Fin(_)
  x

# what the map over the rows carries: the grid, with w its width and h its height
def RowEnv(-A: Data, w: Nat, h: Nat) -> Data:
  Sigma<&2, &2, Grid<A>, g =>
    Sigma<&2, &2, {Grid.width(A, g) == w : Nat}, _ =>
      {Grid.height(A, g) == h : Nat}>>

# what the map over one row carries: the grid, w its width, and the row's y
def CellEnv(-A: Data, w: Nat) -> Data:
  Sigma<&2, &2, Grid<A>, g =>
    Sigma<&2, &2, {Grid.width(A, g) == w : Nat}, _ =>
      Fin.Fin(Grid.height(A, g))>>

# one cell: x is a Fin of the row's length w2, cast to the grid's width
def map_cell(
  ~A: Data, ~B: Data,
  ~f: @grid:Grid<A>
    ->@x:Fin.Fin(Grid.width(A, grid))
    ->@y:Fin.Fin(Grid.height(A, grid))
    ->@v:A->B,
  -w2: Nat, ec: CellEnv(A, w2), x: Fin.Fin(w2), v: A
)->B:
  match ec:
    case Tuple{+g, r}:
      match r:
        case Tuple{pw, y}:
          f(g, cast(Grid.width(A, g), w2, pw, x), y, v)

# one row: y is a Fin of the column's length h, cast to the grid's height
def map_row(
  ~A: Data, ~B: Data,
  ~f: @grid:Grid<A>
    ->@x:Fin.Fin(Grid.width(A, grid))
    ->@y:Fin.Fin(Grid.height(A, grid))
    ->@v:A->B,
  +w: Nat, -h: Nat, eo: RowEnv(A, w, h), y: Fin.Fin(h), row: Vec.Vec(A, w)
)->Vec.Vec(B, w):
  match eo:
    case Tuple{+g, r}:
      match r:
        case Tuple{pw, ph}:
          Vec.map_with(
            Unit, (u => w2 => CellEnv(A, w2)), (u => A), (u => B),
            (u => w2 => ec => x => v => map_cell(~A, ~B, ~f, w2, ec, x, v)),
            Unit{}, w, row,
            Tuple{g, Tuple{pw, cast(Grid.height(A, g), h, ph, y)}})

def map_with(
  ~A: Data, ~B: Data,
  ~f: @grid:Grid<A>
    ->@x:Fin.Fin(Grid.width(A, grid))
    ->@y:Fin.Fin(Grid.height(A, grid))
    ->@v:A->B,
  self: Grid<A>
)->Grid<B>:
  match self:
    case Grid{+width, +height, +cells}:
      Grid{
        width, height,
        Vec.map_with(
          Nat, (w => h => RowEnv(A, w, h)),
          (w => Vec.Vec(A, w)), (w => Vec.Vec(B, w)),
          (w => h => eo => y => row => map_row(~A, ~B, ~f, w, h, eo, y, row)),
          width, height, cells,
          Tuple{Grid{width, height, cells}, Tuple{{==}, {==}}}
        )
      }



# def List_is_eq(
#   ~a:Quant,
#   ~A: Kind(a),
#   ~A.is_eq: A->A->Bool,
#   xs: List<a,A>,
#   ys: List<a,A>
# )->Bool:
#   match xs ys:
#     case h <> t h2 <> t2:
#       A.is_eq(h,h2) && List_is_eq(a,A,A.is_eq,t,t2)
#     case [] Nil{}:
#       True{}
#     case _ _:
#       False{}
    

# def eq(a: Grid, b: Grid)->Bool:
#   match a b:
#     case Grid{cells, width, height} Grid{cells2, width2, height2}:
#         Nat.is_eq(width,width2)
#       &&
#         Nat.is_eq(height, height2)
#       &&
#         List_is_eq(
#           &2,+List<Char>,
#           List_is_eq(&2, Char, Char.is_eq)
#           cells,cells2
#         )

# def find_first(~f:Char->Bool,self:Grid)->MPoint:
#   traverse(
#     MPoint,
#     grid=>x=>y=>c=>acc=>Maybe.or(
#       &2,Point,acc,
#       Maybe.map(
#         &2,Char,Point,_=>Point.new(x,y),
#         Maybe.filter(
#           Char,f,
#           get(Some{grid},Point.new(x,y))
#         )
#       )
#     ),
#     self,
#     None{}
#   )

# def find_all(~f:Char->Bool,self:Grid)->Point.s:
#   traverse(
#     Point.s,
#     grid=>x=>y=>c=>+acc=>Maybe.default(
#       &2,Point.s,
#       Maybe.map(
#         &2,Char,Point.s,_=>Point.new(x,y)<>acc,
#         Maybe.filter(
#           Char,f,
#           get(Some{grid},Point.new(x,y))
#         )
#       ),
#       acc
#     ),
#     self,
#     []
#   )
