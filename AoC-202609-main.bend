# https://adventofcode.com/2026/day/9

import Base
import Grid.bend as Grid
import AoC-202609-data.bend as D
import Point.bend as Point
import ./DNat.bend as DNat
import ./lib.bend as L
import ./debug.bend as Debug
import ./Set.bend as Set
import ./Maybe.bend as Maybe
import ./Grid.bend as Grid2
import ./Pair2.bend as Pair2
import ./String.bend as String
import ./Map.bend as Map
import ./Explorer.bend as Explorer
import ./List.bend as List

def Grid()->Data:
  Grid.Grid

def DNat()->Data:
  DNat.DNat

def Point()->Data:
  Point.Point

def MPoint()->Data:
  Maybe<&2,Point>

def MPoint.show(self:MPoint)->String:
  Maybe.show(
    &2,Point,Point.show,self
  )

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

def no_dot(c:MChar)->MChar:
  Maybe.filter(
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
  Maybe.filter(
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

type Config is Data:
  Config{grid:Grid,p:MPoint}

def Config.grid(self:Config)->Grid:
  match self:
    case Config{grid, p}:
      grid

def Config.is_full(self:Config)->Bool:
  match self:
    case Config{grid, p}:
      match p:
        case None{}:
          True{}
        case Some{value}:
          False{}

def Config.show(self:Config)->String:
  match self:
    case Config{grid, p}:
      "Config{"++Grid.show2(Some{grid})++","++
      MPoint.show(p)++"}"
      
def Config.new(grid:Grid)->Config:
  +grid = grid
  Config{
    grid,
    Grid.find_first(
      Char.is_eq('.'),
      grid
    )
  }

def Chars()->Data:
  +List<Char>

def Chars.show(xs:Chars)->String:
  List.show(
    &2,Char,Char.show,xs
  )

def MSet()->Data:
  Maybe<&2,Set>

type ValidChars is Data:
  VC{
    top:Bool,left:Bool,right:Bool,bottom:Bool
  }

def VC.show(self:ValidChars)->String:
  match self:
    case VC{top, left, right, bottom}:
      "VC{"++Bool.show(top)++","++
      Bool.show(left)++","++
      Bool.show(right)++","++
      Bool.show(bottom)++"}"

def MSet.new(+xs:String.s)->MSet:
  Bool.pick(
    MSet,
    List.is_empty(&2,String,xs),
    None{},
    Some{Set.from_list(xs)}
  )

def VC.default()->ValidChars:
  VC{False{},False{},False{},False{}}

type VS is Data:
  VS{top:Set,left:Set,right:Set,bottom:Set}

def sets()->VS:
  VS{
    Set.from_list(["|","F","7"])
    Set.from_list(["-","F","L"])
    Set.from_list(["-","7","J"])
    Set.from_list(["|","L","J"])
  }

def MChar.is_valid(
  self:MChar,
  +req:Bool,
  +set:Set
)->Bool:
  match self:
    case None{}:
      Bool.not(req)
    case Some{+value}:
        (req && (Char.is_eq(value,'.') || Set.has2(set,Char.show(value))))
      ||
        (Bool.not(req) && Bool.not(Set.has2(set,Char.show(value))))

def MChar.show(self:MChar)->String:
  Maybe.show(
    &2,Char,Char.show,self
  )

def MChar.is_valid2(
  +self:MChar,
  +req:Bool,
  +set:Set
)->Bool:
  #Debug.trace(
  #  Bool,MChar.show(self)++Bool.show(req)++Set.show(set)++Bool.show(MChar.is_valid(self,req,set)),
    MChar.is_valid(self,req,set)
  #)

def VC.is_valid(
  self:ValidChars,
  vs:VS,
  atop:MChar,
  aleft:MChar,
  aright:MChar,
  abottom:MChar
)->Bool:
  match self:
    case VC{top, left, right, bottom}:
      match vs:
        case VS{tops, lefts, rights, bottoms}:
            MChar.is_valid2(atop,top,tops)
          &&
            MChar.is_valid2(aleft,left,lefts)
          &&
            MChar.is_valid2(aright,right,rights)
          &&
            MChar.is_valid2(abottom,bottom,bottoms)

def map()->Map<&2,ValidChars>:
  Map.from_list(&2,ValidChars,[
    ("|",VC{
      True{}
      False{}
      False{}
      True{}
    })
    ("-",VC{
      False{}
      True{}
      True{}
      False{}
    })
    ("F",VC{
      False{}
      False{}
      True{}
      True{}
    })
    ("7",VC{
      False{}
      True{}
      False{}
      True{}
    })
    ("L",VC{
      True{}
      False{}
      True{}
      False{}
    })
    ("J",VC{
      True{}
      True{}
      False{}
      False{}
    })
  ])

def is_valid(grid:Grid,+p:Point,+c:Char)->Bool:
  +vc = Map.get2(
    ValidChars,map,VC.default,
    Char.show(c)
  )
  +grid = grid
  +top = get_cell(grid,p,DNat.zero,DNat.mone,Set.new)
  +left = get_cell(grid,p,DNat.mone,DNat.zero,Set.new)
  +right = get_cell(grid,p,DNat.one,DNat.zero,Set.new)
  +bottom = get_cell(grid,p,DNat.zero,DNat.one,Set.new)
  +ret = VC.is_valid(vc,sets,top,left,right,bottom)
  #Debug.trace(Bool,Point.show(p)++Char.show(c)++Bool.show(ret)++VC.show(vc),
    ret
  #)

def Config.actions.filter(
  +grid:Grid
  +p:Point,
  xs:Chars
)->Chars:
  match xs:
    case []:
      []
    case +h <> t:
      +t = Config.actions.filter(grid,p,t)
      Bool.pick(
        Chars,
        is_valid(grid,p,h),
        h<>t,
        t
      )

def Config.actions(self:Config)->Chars:
  match self:
    case Config{grid, p}:
      Maybe.default(
        &2,Chars,
        Maybe.map(
          &2,Point,Chars,
          p=>Config.actions.filter(
            grid,p,
            ['|','-','F','7','L','J']
          ),
          p
        ),
        []
      )

def actions(config:String)->Chars:
  Maybe.default(
    &2,Chars,
    Maybe.map(
      &2,Grid,Chars,
      grid=>Config.actions(Config.new(grid)),
      Grid.from_string(config)
    ),
    []
  )

def Config.exec(self:Config,action:Char)->Config:
  match self:
    case Config{grid, Some{p}}:
      Config.new(Grid.set(grid,p,action))
    case _:
      self

def exec(config:String,action:Char)->String:
  Maybe.default(
    &2,String,
    Maybe.map(
      &2,Grid,String,
      grid=>Grid.show2(Some{Config.grid(Config.exec(
        Config.new(grid),action
      ))}),
      Grid.from_string(config)
    ),
    ""
  )

def accept(config:String)->Bool:
  +config = config
  +isComplete = Maybe.default(
    &2,Bool,Maybe.map(
      &2,Grid,Bool,
      grid=>Config.is_full(Config.new(grid)),
      Grid.from_string(config)
    ),False{}
  )
  L.If(
    Bool
    isComplete
    _=>Debug.trace(
      Bool,"**************\n"++config,
      isComplete
    )
    _=>False{}
  )

def Grid_count(~f:Char->Bool,self:Grid)->Nat:
  match self:
    case Grid2.Grid{cells, width, height}:
      # List.tclength(
      #   &2,Char,
      #   List.filter(
      #     Char,f,
      #     List.concat(&2,Char,cells)
      #   )
      # )
      List.sum(
        List.map2(
          +List<Char>,
          Nat,
          xs=>List.length(&2,Char,
            List.filter(
              Char,f,xs
            )
          ),
          cells
        ),
        0n
      )

def exec2(+grid:Grid)->Set:
  +n = Grid_count(Char.is_eq('.'),grid)
  Explorer.Explo.visited(
    Explorer.explore(
      Grid,
      Char,
      Explorer.Explo,
      Explorer.STR{
        grid=>[Grid.show2(Some{grid})],
        _=>actions,
        _=>exec
      },
      _=>accept,
      Explorer.Guide{
        _=>False{},
        _=>False{},
        explo=>_=>_=>_=>explo
      },
      Explorer.Explo.new,
      grid,
      Debug.trace(
        Nat,"nb to fill: "++Nat.show(n),
        n
      ),
    )
  )

def drop(-A:Type,x:A)->String:
  ""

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
        test1mr
    ))
    IO.print("-----------")
    IO.print(Grid.show2(
      test1mc
    ))
    IO.print("-----------")
    IO.print(Grid.show2(
        test1c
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
        test1mr
      )
    ))

    IO.print(Maybe.show(
      &2,Config,Config.show,
      Maybe.map(
        &2,Grid,Config,Config.new,
        test1mr
      )
    ))

    IO.print(Maybe.show(
      &2,Chars,Chars.show,
      Maybe.map(
        &2,Grid,Chars,
        grid=>Config.actions(Config.new(grid)),
        test1mr
      )
    ))

    IO.print("***********\n"++Maybe.show(
      &2,Set,drop(Set),
      Maybe.map(
        &2,Grid,Set,
        grid=>exec2(grid),
        #test1mr
        #test3mr
        data1mr
      )
    ))