import Base
import ./AoC-202610-data.bend as D
import ./Re.bend as Re
import ./String.bend as String
import ./MyResult.bend as MyResult
import ./List.bend as List
import ./Grid.bend as Grid
import ./Maybe.bend as Maybe
import ./Point.bend as Point
import ./DNat.bend as DNat
import ./Explorer.bend as Explorer
import ./Nat.bend as Nat
import ./Set.bend as Set
import ./lib.bend as L
import ./debug.bend as Debug

def MyResult(
  -a: Quant, -A: Kind(a)
)->Kind(a):
  MyResult.MyResult(a,A)

def Grid()->Data:
  Grid.Grid

def Point()->Data:
  Point.Point

def DNat()->Data:
    DNat.DNat

type Region is Data:
  Region{
    grid:Grid,
    robots:Point.s,
    shelters:Point.s
  }

def Region.parse(s:String)->MyResult(&2,Region):
  +s = s
  do MyResult<&2,Region>:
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
    +shelters: Point.s =
      Grid.find_all(
        Char.is_eq('S'),grid
      )
    grid: Grid = List.foldr(
      &2,Point,Grid,
      p=>grid=>Grid.set(grid,p,'.'),
      robots,grid
    )
    grid: Grid = List.foldr(
      &2,Point,Grid,
      p=>grid=>Grid.set(grid,p,'.'),
      shelters,grid
    )
    #grid: Grid = Grid.set(grid,robot,'.')
    Done{Region{grid,robots,shelters}}

def Region.show(self:Region)->String:
  match self:
    case Region{grid,robots,shelters}:
      "Region{\n"++Grid.show2(Some{grid})++
      ","++Point.s.show(robots)++","++
      Point.s.show(shelters)++"}"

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
  m:MyResult(&2,Re.Match),
  acc:String.s
)->MyResult(&2,String.s):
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
  ~f: A->MyResult(&2,B),
  xs: +List<A>,
  acc: +List<B>
)->MyResult(&2,+List<B>):
  match xs:
    case []:
      Done{acc}
    case h <> t:
      do MyResult<&2,+List<B>>:
        h: B <- f(h)
        List_map3.go(
          A,B,f,t,h<>acc
        )

def List_map3(
  ~A: Data,
  ~B: Data,
  ~f: A->MyResult(&2,B),
  xs: +List<A>,
)->MyResult(&2,+List<B>):
  List_map3.go(
    A,B,f,xs,[]
  )

def World.parse(+s:String)->MyResult(&2,World):
  do MyResult<&2,World>:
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

type Config is Data:
  Config{robots:Point.s}

def Point_ser(self: Point)->String:
  match self:
    case Point.Point{x, y}:
      Nat.show(x)++"-"++Nat.show(y)

def Config.show(self:Config)->String:
  match self:
    case Config{robots}:
      String.tcjoin(
        List.map2(
          Point,String,Point_ser,robots
        ),
        ","
      )

def Point_parse(xs: String.s)->Point:
  match xs:
    case x <> y <> t:
      Point.new(Nat.parse(x),Nat.parse(y))
    case _:
      Point.new(0n,0n)

def Config.parse(self: String)->Config:
  Config{
    List.map2(
      String,Point,s=>Point_parse(String.split(s,'-')),
      String.split(self,',')
    )
  }

type Action is Data:
  Up{id:Nat}
  Left{id:Nat}
  Right{id:Nat}
  Down{id:Nat}

def Actions()->Data:
  +List<Action>

def initial(
  region: Region,
)->+List<Config>:
  match region:
    case Region{grid, robots, shelters}:
      [Config{robots}]
      #[Config{[Point.new(1n,1n)]}]

def Action.id(actuon:Action)->Nat:
  match actuon:
    case Up{id}:
      id
    case Left{id}:
      id
    case Right{id}:
      id
    case Down{id}:
      id

def Action.dx(actuon:Action)->DNat:
  match actuon:
    case Up{id}:
      DNat.zero
    case Left{id}:
      DNat.mone
    case Right{id}:
      DNat.one
    case Down{id}:
      DNat.zero

def Action.dy(actuon:Action)->DNat:
  match actuon:
    case Up{id}:
      DNat.mone
    case Left{id}:
      DNat.zero
    case Right{id}:
      DNat.zero
    case Down{id}:
      DNat.one

def Action.is_valid(
  grid: Grid, p: Point, +self: Action
)->Bool:
  Maybe.default(
    &2,Bool,
    Maybe.map(
      &2,Char,Bool,Char.is_eq('.'),
      Grid.get(
        Some{grid},
        Point.plus(
          p,Action.dx(self),Action.dy(self)
        )
      )
    ), False{}
  )

def keep_valid(
  +grid: Grid, +p: Point, self: Actions
)->Actions:
  match self:
    case []:
      []
    case +h <> t:
      +t = keep_valid(grid,p,t)
      Bool.pick(
        Actions,
        Action.is_valid(grid,p,h),
        h<>t,
        t
      )

def possible_actions(
  grid: Grid,
  +id: Nat,
  p: Point
)->Actions:
  keep_valid(
    grid,p,
    [Up{id},Left{id},Right{id},Down{id}]
  )

def actions.go(
  +grid: Grid,
  robots: Point.s,
  acc: Actions,
  +id: Nat
)->Actions:
  match robots:
    case []:
      acc
    case h <> t:
      actions.go(
        grid,t,
        List.append(
          &2,Action,
          possible_actions(grid,id,h),acc
        ),
        1n+id
      )

def actions(
  region: Region,
  config: Config
)->Actions:
  match region config:
    case Region{grid, _, shelters} Config{robots}:
      actions.go(grid, robots, [], 0n)

def Config.move(
  config: Config,
  +robot_id: Nat,
  dx: DNat, dy: DNat
)->Config:
  match config:
    case Config{+robots}:
      Maybe.default(
        &2,Config,
        Maybe.map(
          &2,Point,Config,
          p=>Config{List.set(
            &2,Point,robots,robot_id,
            Point.plus(p,dx,dy)
          )},
          List.get(
            &2,Point,robots,robot_id
          )
        ),
        config
      )

def Config.execute(
  region: Region,
  config:Config,
  +action:Action
)->Config:
  Config.move(
    config,
    Action.id(action),
    Action.dx(action),
    Action.dy(action)
  )

def initial_string(region: Region)->String.s:
  List.map2(
    Config,String,Config.show,initial(region)
  )

def actions_string(
  region: Region, config: String
)->Actions:
  actions(region,Config.parse(config))

def execute_string(
  region: Region,
  config: String,
  action: Action
)->String:
  Config.show(
    Config.execute(
      region, Config.parse(config), action
    )
  )

def accept(
  region: Region, config: Config
)->Bool:
  match region config:
    case Region{grid, _, shelters} Config{robots}:
      Point.s.is_eq(shelters, robots)

def accept_string(
  region: Region, config: String
)->Bool:
  +ret = accept(region, Config.parse(config))
  L.If(
    Bool,
    ret
    _=>Debug.trace(Bool,"found",ret),
    _=>ret
  )

def exec1(world: World)->Set:
  match world:
    case World{Nil{}}:
      Set.new()
    case World{region<>t}:
      Explorer.explore(
        Region,
        Action,
        Explorer.STR{
          initial_string,
          actions_string,
          execute_string
        },
        accept_string,
        region,
        100n
      )

def main()->IO(Unit):
  +world = World.parse(D.test1)
  do IO<Unit>:
    IO.print(MyResult.show(
      &2,World,World.show,world
    ))

    # List.sort in Set.show overflows the stack
    IO.print(MyResult.show(
      &2,Set,Set.show,
      MyResult.map(
        &2,World,Set,exec1,world
      )
    ))