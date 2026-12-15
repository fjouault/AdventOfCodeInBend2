# https://adventofcode.com/2026/day/10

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
import ./GenericGrid.bend as GenericGrid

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

def GenericGrid(-A: Data)->Data:
  GenericGrid.Grid<A>

type Region is Data:
  Region{
    grid:Grid,
    robots:Point.s,
    shelters:Point.s
  }

def Region.width(self: Region)->Nat:
  match self:
    case Region{grid, robots, shelters}:
      match grid:
        case Grid.Grid{cells, width, height}:
          width

def Region.height(self: Region)->Nat:
  match self:
    case Region{grid, robots, shelters}:
      match grid:
        case Grid.Grid{cells, width, height}:
          height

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
        Char.is_eq('@'),
        # Debug.trace(Grid,"here",
          grid
        # )
      )
      #"error: could not find robot @ in:\n"++s
    +shelters: Point.s =
      Grid.find_all(
        Char.is_eq('S'),
        # Debug.trace(Grid,"here",
          grid
        # )
      )
    grid: Grid = List.foldl(
      &2,Point,Grid,
      grid=>p=>Grid.set(grid,p,'.'),
      robots,
      # Debug.trace(Grid,"here",
        grid
      # )
    )
    grid: Grid = List.foldl(
      &2,Point,Grid,
      grid=>p=>Grid.set(grid,p,'.'),
      shelters,
      # Debug.trace(Grid,"here",
        grid
      # )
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

def World.parse.go(
  fuel: Nat,
  +s:String,
  +splitter:Re.Regex,
  m:MyResult(&2,Re.Match),
  acc:String.s
)->MyResult(&2,String.s):
  match fuel:
    case 0n:
      Done{List.reverse(&2,String,s<>acc)}
    case 1n+fuelp:
      match m:
        case Fail{error}:
          Done{List.reverse(&2,String,s<>acc)}
        case Done{[Some{+value}]}:
          h = Re.Span.get(Re.Span.new(
            0,Re.Span.start(value)
          ),s)
          +tail = Re.Span.get(Re.Span.new(
            Re.Span.end(value),
            U32.from_nat(String.tclength(s))
          ),s)
          World.parse.go(
            fuelp,tail,splitter,
            # Debug.trace(MyResult(&2,Re.Match),"here",
              Re.find(splitter,tail)
            # ),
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
      Done{List.reverse(&2,B,acc)}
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
      # Debug.trace(Nat,"length",
        String.tclength(s),
      # ),
      s,splitter,Re.find(splitter,s),[]
    )
    xs: +List<Region> <- List_map3(
      String,Region,Region.parse,
      # Debug.trace(String.s,"here",
        xs
      # )
    )
    # Debug.trace(MyResult(&2,World),"here",
    Done{World{
      # Debug.trace(+List<Region>,"here",
        xs
      # )
    }}
    # )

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

def actions2.go(
  +region: Region,
  +config: Config,
  actions: Actions,
  +only_id: Maybe<&2, Nat>
)->Actions:
  match region config:
    case Region{grid, _, shelters} Config{robots}:
      match actions:
        case []:
          []
        case +h <> +t:
          +id = Action.id(h)
          L.If(
            Actions,
            Maybe.is_eq(
              Point, Point.is_eq,
              List.get(
                &2, Point, shelters, id
              ),
              List.get(
                &2, Point, robots, id
              )
            ),
            _=>actions2.go(region, config, t, only_id),
            _=>
              L.If(
                Actions,
                  Maybe.is_none(&2, Nat, only_id)
                ||
                  Maybe.is_eq(
                    Nat, Nat.is_eq, only_id, Some{id}
                  )
                ,
                _=>h<>actions2.go(region, config, t, Some{id})
                _=>[]
              )
          )

# filter actions to make sure we start moving
# a robot only after all its predecessors
# have reached a shelter
# this basically optimizes by breaking symmetries
def actions2(
  +region: Region,
  +config: Config
)->Actions:
  actions2.go(
    region, config, actions(region, config),
    None{}
  )

def actions_string(
  region: Region, config: String
)->Actions:
  actions2(region,Config.parse(config))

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

def exec1.go(
  regions: +List<Region>,
  acc: Nat.s
)->Nat.s:
  match regions:
    case Nil{}:
      acc
    case region<>t:
      exec1.go(
        t,
        Explorer.Explo.accepted_depth(
          Explorer.explore(
            Region,
            Action,
            Explorer.Explo,
            Explorer.STR{
              initial_string,
              actions_string,
              execute_string
            },
            accept_string,
            Explorer.Guide{
              _=>True{},
              explo=>
                +explo = explo
                L.If(
                  Bool,
                  Explorer.Explo.accepted(explo),
                  _=>
                    Debug.trace(
                      Bool,""++Nat.show(
                        Explorer.Explo.accepted_depth(explo)
                      ),
                      True{}
                    ),
                  _=>False{}
                )
              explo=>r=>depth=>config=>explo
            },
            Explorer.Explo.new(),
            Debug.debug(
              Region,"",Region.show,
              region
            ),
            4290000000n
          )
        )<>acc
      )

def exec1(world: World)->Nat:
  match world:
    case World{regions}:
      List.product(
        exec1.go(regions, []),
        1n
      )

# broadcast actions
def BAction()->Data:
  Actions

def BActions()->Data:
  +List<Actions>

def Action.show_dir(self: Action)->String:
  match self:
    case Up{id}:
      "Up"
    case Left{id}:
      "Left"
    case Right{id}:
      "Right"
    case Down{id}:
      "Down"

def bactions(
  region: Region, config: Config
)->BActions:
  match config:
    case Config{+robots}:
      +actions = Set.from_list(
        List.map2(
          Action,String,Action.show_dir,
          actions(region, config)
        )
      )
      List.concat(
        &2,BAction,
        [
          Bool.pick(
            BActions,
            Set.has2(actions,"Up"),
            [List.imap2(
              Point,Action,i=>_=>Up{i},
              robots
            )],
            []
          ),
          Bool.pick(
            BActions,
            Set.has2(actions,"Left"),
            [List.imap2(
              Point,Action,i=>_=>Left{i},
              robots
            )],
            []
          ),
          Bool.pick(
            BActions,
            Set.has2(actions,"Right"),
            [List.imap2(
              Point,Action,i=>_=>Right{i},
              robots
            )],
            []
          ),
          Bool.pick(
            BActions,
            Set.has2(actions,"Down"),
            [List.imap2(
              Point,Action,i=>_=>Down{i},
              robots
            )],
            []
          )
        ]
      )

def Action.show(self: Action)->String:
  match self:
    case Up{id}:
      "Up{"++Nat.show(id)++"}"
    case Left{id}:
      "Left{"++Nat.show(id)++"}"
    case Right{id}:
      "Right{"++Nat.show(id)++"}"
    case Down{id}:
      "Down{"++Nat.show(id)++"}"

def bexecute.go(
  bactions: Actions, +region: Region,
  +config: Config, +actions: Set
)->Config:
  match bactions:
    case []:
      config
    case +h <> t:
      bexecute.go(
        t,region,
        L.If(
          Config,
          Set.has2(actions, Action.show(h)),
          _=>Config.execute(region,config,h),
          _=>config
        ),actions
      )

def bexecute(
  region: Region, config: Config,
  baction: BAction
)->Config:
  +region = region
  +config = config
  +actions = Set.from_list(
    List.map2(
      Action,String,Action.show,
      actions(region, config)
    )
  )
  bexecute.go(
    baction, region, config, actions
  )

def exec2.go(
  regions: +List<Region>,
  acc: Nat.s
)->Nat.s:
  match regions:
    case Nil{}:
      acc
    case region<>t:
      exec2.go(
        t,
        Explorer.Explo.accepted_depth(
          Explorer.explore(
            Region,
            BAction,
            Explorer.Explo,
            Explorer.STR{
              initial_string,
              Explorer.stringify_actions(
                Region,Config,BAction,
                Config.parse,
                bactions
              ),
              Explorer.stringify_execute(
                Region,Config,BAction,
                Config.show, Config.parse,
                bexecute
              )
            },
            accept_string,
            Explorer.Guide{
              _=>True{},
              explo=>
                +explo = explo
                L.If(
                  Bool,
                  Explorer.Explo.accepted(explo),
                  _=>
                    Debug.trace(
                      Bool,""++Nat.show(
                        Explorer.Explo.accepted_depth(explo)
                      ),
                      True{}
                    ),
                  _=>False{}
                ),
              explo=>r=>depth=>config=>explo
            },
            Explorer.Explo.new,
            Debug.debug(
              Region,"",Region.show,
              region
            ),
            4290000000n
          )
        )<>acc
      )

def exec2(world: World)->Nat:
  match world:
    case World{regions}:
      List.product(
        exec2.go(regions, []),
        1n
      )

def Region.swap(self: Region)->Region:
  match self:
    case Region{grid, robots, shelters}:
      Region{grid, shelters, robots}

# does not change the result for exec1
# but changes it for exec2
def World.swap(self: World)->World: 
  match self:
    case World{regions}:
      World{List.map2(
        Region,Region,Region.swap,regions
      )}

def Region.to_dists(
  +region: Region
)->GenericGrid(Nat):
  Explorer.explore(
    Region, Action, GenericGrid(Nat),
    Explorer.STR{
      initial_string,
      actions_string,
      execute_string
    },
    _=>_=>False{},
    Explorer.Guide{
      _=>False{},
      _=>False{},
      explo=>r=>depth=>config=>r
    }
    GenericGrid.replicate(
      Nat,
      Region.width(region),
      Region.height(region),
      0n
    ),
    region, 1000000n
  )

def World.to_dists(
  world: World
)->GenericGrid(Nat):
  match world:
    case World{region <> _}:
      Region.to_dists(region)
    case _:
      GenericGrid.replicate(Nat,0n,0n,0n)

def main()->IO(Unit):
  +data1 =
    # Debug.trace(MyResult(&2,World),"data1 parsed",
      World.parse(D.data1)
    # )
  +test1 = World.parse(D.test1)
  do IO<Unit>:
    IO.print(MyResult.show(
      &2,World,World.show,data1
    ))

    # List.sort in Set.show overflows the stack
    IO.print(MyResult.show(
      &2,Nat,
      #x=>List.tcshow(&2,String,x=>x,Set.to_list(x)),
      Nat.show,#x=>(Set.size(x)),
      MyResult.map(
        &2,World,Nat,x=>exec2(
          x
        ),
        test1
      )
    ))

    #IO.sleep(20000)