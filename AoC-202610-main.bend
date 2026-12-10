import Base
import ./AoC-202610-data.bend as D
import ./Re.bend as Re
import ./String.bend as String
import ./MyResult.bend as MyResult
import ./List.bend as List
import ./Grid.bend as Grid
import ./Maybe.bend as Maybe
import ./Point.bend as Point

def MyResult()->Data->Data:
  MyResult.MyResult

def Grid()->Data:
  Grid.Grid

def Point()->Data:
  Point.Point

type Region is Data:
  Region{grid:Grid,robots:Point.s}

def Region.parse(s:String)->MyResult(Region):
  +s = s
  do MyResult<Region>:
    +grid: Grid <- Maybe.ok_or(
      &2,&2,String,Grid,
      Grid.from_string(s),
      "error: could not parse grid:\n"++s
    )
    +robots: Point.s =
      Grid.find_all(
        Char.is_eq('@'),grid
      )
      #"error: could not find robot @ in:\n"++s
    #grid: Grid = Grid.set(grid,robot,'.')
    Done{Region{grid,robots}}

def Region.show(self:Region)->String:
  match self:
    case Region{grid,robot}:
      "Region{\n"++Grid.show2(Some{grid})++"}"

type World is Data:
  World{regions:+List<Region>}

def World.show(self:World)->String:
  match self:
    case World{regions}:
      "World{"++List.tcshow(
        &2,Region,Region.show,regions
      )++"}"

def World.parse.go?(
  +s:String,
  +splitter:Re.Regex,
  m:MyResult(Re.Match),
  acc:String.s
)->MyResult(String.s):
  match m:
    case Fail{error}:
      Done{List.reverse(&2,String,s<>acc)}
    case Done{[Some{+value}]}:
      h = Re.Span.get(Re.Span.new(
        0,Re.Span.start(value)
      ),s)
      +tail = Re.Span.get(Re.Span.new(
        Re.Span.end(value),
        U32.from_nat(String.length(s))
      ),s)
      World.parse.go(
        tail,splitter,
        Re.find(splitter,tail),
        h<>acc
      )
    case Done{m}:
      Fail{"could not understand match: "++
        Re.Match.show(m)
      }

def List_map3.go(
  ~A: Data,
  ~B: Data,
  ~f: A->MyResult(B),
  xs: +List<A>,
  acc: +List<B>
)->MyResult(+List<B>):
  match xs:
    case []:
      Done{acc}
    case h <> t:
      do MyResult<+List<B>>:
        h: B <- f(h)
        List_map3.go(
          A,B,f,t,h<>acc
        )

def List_map3(
  ~A: Data,
  ~B: Data,
  ~f: A->MyResult(B),
  xs: +List<A>,
)->MyResult(+List<B>):
  List_map3.go(
    A,B,f,xs,[]
  )

def World.parse(+s:String)->MyResult(World):
  do MyResult<World>:
    +splitter: Re.Regex <- Re.compile("\n\n")
    xs: String.s <- World.parse.go(
      s,splitter,Re.find(splitter,s),[]
    )
    xs: +List<Region> <- List_map3(
      String,Region,Region.parse,
      xs
    )
    Done{World{
      xs
    }}

def main()->IO(Unit):
  world = World.parse(D.test1)
  do IO<Unit>:
    IO.print(MyResult.show(
      World,World.show,world
    ))