# https://adventofcode.com/2026/day/7

import Base
import ./AoC-202607-data.bend as D
import ./Pair2.bend as Pair2
import ./String.bend as String
import ./List.bend as List
import ./Set.bend as Set
import ./debug.bend as Debug
import ./Nat.bend as Nat
import ./Point.bend as Point
import ./Map.bend as Map
import ./lib.bend as L
import ./Multimap.bend as Multimap
import ./DNat.bend as DNat
import ./Maybe.bend as Maybe
import ./MyResult.bend as MyResult
import ./IO.bend as IO

#import bend-kit-regex@0.9.0.3/regex.bend as Re
import Re.bend as Re

def debug()->Bool:
  False{}

def Multimap(-A: Data)->Data:
  Multimap.Multimap<A>

def Pair2(-A: Data, -B: Data)->Data:
  Pair2.Pair2(A,B)

type Instr is Data:
  At{name:String,x:Nat,y:Nat}
  From{name:String,dx:DNat.DNat,dy:DNat.DNat,from:String}
  Between{name:String,a:String,b:String}
  # to reverse Between:
  Reflect{name:String,a:String,b:String}
  # to mark already visited dead ends
  NotFeasible{name:String}

# def Instr.default()->Instr:
#   At{"INVALID",0n,0n}

def Instr.name(self:Instr)->String:
  match self:
    case At{name, x, y}:
      name
    case From{name, dx, dy, from}:
      name
    case Between{name, a, b}:
      name
    case Reflect{name,a,b}:
      name
    case NotFeasible{name}:
      name

def Instr.show(self:Instr)->String:
  match self:
    case At{name, x, y}:
      "At{"++name++","++Nat.show(x)++
      ","++Nat.show(y)++"}"
    case From{name, dx, dy, from}:
      "From{"++name++","++DNat.show(dx)++
      ","++DNat.show(dy)++","++from++"}"
    case Between{name, a, b}:
      "Between{"++name++","++a++","++b++"}"
    case Reflect{name, a, b}:
      "Reflect{"++name++","++a++","++b++"}"
    case NotFeasible{name}:
      "NotFeasible{"++name++"}"

def MyResult(
  -a: Quant,
  -A: Kind(a)
)->Kind(a):
  MyResult.MyResult(a,A)

def MInstr()->Data:
  MyResult(&2,Instr)
def MInstrs()->Data:
  +List<MInstr>
def Instrs()->Data:
  +List<Instr>
# LocationInstructions
type LI is Data:
  LI{instrs:Multimap.Multimap<Instr>}

type Pats is Data:
  Pats{
    is_at:Re.Regex,
    is_from:Re.Regex,
    is_between:Re.Regex
  }

# def MRegex()->Data:
#   Maybe<&2,Re.Regex>

def Pats.new()->MyResult(&2,Pats):
  do MyResult<&2,Pats>:
    is_at: Re.Regex <-
      MyResult.map_err(
        &2, Re.Regex,
        s=>"error parsing is_at: "++s
        Re.compile("^([A-Z]+) is at (\\d+),(\\d+)$"),
      )
    is_from: Re.Regex <-
      MyResult.map_err(
        &2,Re.Regex,
        s=>"error parsing is_from: "++s
        Re.compile("^([A-Z]+) is (\\+|-)(\\d+),(\\+|-)(\\d+) from ([A-Z]+)$")
      )
    is_between: Re.Regex <-
      MyResult.map_err(
        &2,Re.Regex,
        s=>"error parsing is_between: "++s
        Re.compile("^([A-Z]+) is between ([A-Z]+) and ([A-Z]+)$")
      )
    return Pats{is_at,is_from,is_between}



# def Match()->Data:
#   List<&2, Maybe<&2, Re.Span>>


def MMatch()->Data:
  #Maybe<&2,Re.Match>
  MyResult(&2,Re.Match)
def MMatch.show(self: MMatch)->String:
  MyResult.show(
    &2,Re.Match,
    Re.Match.show,
    self
  )
def MMatches()->Data:
  +List<MMatch>

# def Span.get(self:Re.Span,s:String)->String:
#   match self:
#     case Re.Span{+start, end}:
#       String.take(
#         String.drop(s,U32.to_nat(start))
#         U32.to_nat((end - start:U32))
#       )
def Instr.At.from(+s:String,m:MMatch)->MInstr:
  match m:
    case Done{[Some{a},Some{b},Some{c},Some{d}]}:
      Done{At{
        Re.Span.get(b,s),
        Nat.parse(Re.Span.get(c,s)),
        Nat.parse(Re.Span.get(d,s))
      }}
    case _:
      Fail{"error: could not convert match to At: "++MMatch.show(m)}
def Instr.From.from(+s:String,+m:MMatch)->MInstr:
  match m:
    case Done{[Some{a},Some{b},Some{c},Some{d},Some{e},Some{f},Some{g}]}:
      Done{From{
        Re.Span.get(b,s),
        DNat.DNat{String.eq(Re.Span.get(c,s),"-"),Nat.parse(Re.Span.get(d,s))},
        DNat.DNat{String.eq(Re.Span.get(e,s),"-"),Nat.parse(Re.Span.get(f,s))},
        Re.Span.get(g,s)
      }}
    case _:
     # Debug.trace(MInstr,"failed to parse "++Maybe.show(&2,Match,Match.show,m),
       Fail{"error: could not convert match to From: "++MMatch.show(m)}
      #)
def Instr.Between.from(+s:String,m:MMatch)->MInstr:
  match m:
    case Done{[Some{a},Some{b},Some{c},Some{d}]}:
      Done{Between{
        Re.Span.get(b,s),
        Re.Span.get(c,s),
        Re.Span.get(d,s)
      }}
    case _:
      Fail{"error: could not convert match to At: "++MMatch.show(m)}

def parse(pats:Pats,+s:String)->MInstr:
  match pats:
    case Pats{is_at, is_from, is_between}:
      MyResult.or_else(
        &2,Instr
        Instr.At.from(s,Re.find(is_at,s))
        err1=>MyResult.or_else(
          &2,Instr
          Instr.From.from(s,Re.find(is_from,s))
          err2=>MyResult.map_err(
            &2,Instr,
            err3=>err1++" AND "++err2++" AND "++err3
            Instr.Between.from(s,Re.find(is_between,s))
          )
        )
      )

def Strings()->Data:
  +List<String>
def LI.read.go(+pats:Pats,xs:Strings,acc:MInstrs)->MInstrs:
  match xs:
    case []:
      acc
    case h <> t:
      LI.read.go(pats,t,parse(pats,h)<>acc)

def to_map(
  instrs:MInstrs,
  +acc:Multimap.Multimap<Instr>
)->Multimap.Multimap<Instr>:
  match instrs:
    case []:
      acc
    case Done{+h} <> t:
      to_map(
        t,
        Multimap.add(
          Instr,
          acc,
          Instr.name(h),
          h
        )
      )
    case _ <> t:
      to_map(t,acc)

def LI.parse(s:String)->MyResult(&2,LI):
  do MyResult<&2,LI>:
  pats: Pats <- Pats.new()
  +parsed: MInstrs = LI.read.go(
    pats
    Debug.ctrace(
      Strings, debug,
      _=>"split",
      String.tcsplit(s,'\n')
    )
    []
  )
  return Debug.ctrace(
    LI,debug,
    _=>MyResult.s.show(
      &2,Instr
      Instr.show
      parsed
    ),
    LI{to_map(parsed,Multimap.new(Instr))}
  )

def Instrs.show(self:Instrs)->String:
  List.show(
    &2
    Instr
    Instr.show
    self
  )
def LI.show(self:LI)->String:
  match self:
    case LI{instrs}:
      "LI{"++Multimap.show(
        Instr,
        Instr.show,
        instrs,
      )++"}"

def MPoint()->Data:
  Maybe<&2,Point.Point>

def MPoint.is_eq(x: MPoint, y: MPoint)->Bool:
  Maybe.is_eq(
    Point.Point, Point.is_eq, x, y
  )

def MPoint.map(
  f: Point.Point->Point.Point,
  self:MPoint,
)->MPoint:
  match self:
    case None{}:
      None{}
    case Some{value}:
      Some{f(value)}
def Find()->Data:
  Pair2(MPoint,Multimap(Instr))
def LI.find.go.go.go(
  f:Point.Point->Point.Point->Point.Point,
  a:Point.Point,b:Find
)->Find:
  match b:
    case Tuple{fst, snd}:
      match fst:
        case None{}:
          Tuple{None{},snd}
        case Some{value}:
          Tuple{Some{f(a,value)},snd}
def LI.find.go.go(
  f:Point.Point->Point.Point->Point.Point,
  a:Find,b:Multimap(Instr)->Find
)->Find:
  match a:
    case Tuple{fst,snd}:
      match fst:
        case None{}:
          Tuple{None{},snd}
        case Some{value}:
          LI.find.go.go.go(f,value,b(snd))
  # match a b:
  #   case Some{a} Some{b}:
  #     Some{f(a,b)}
  #   case _ _:
  #     None{}


def Find.map(
  f: Point.Point->Point.Point,
  self:Find,
)->Find:
  match self:
    case Tuple{fst, snd}:
      match fst:
        case None{}:
          Tuple{None{},snd}
        case Some{value}:
          Tuple{Some{f(value)},snd}
def Find.or_else(
  a:Find,
  b:Multimap(Instr)->Find
)->Find:
  match a:
    case Tuple{fst, snd}:
      match fst:
        case None{}:
          b(snd)
        case Some{value}:
          a
def MPoint.show(self:MPoint)->String:
  Maybe.show(&2,Point.Point,Point.show,self)
def Find.show(self:Find)->String:
  match self:
    case Tuple{fst, snd}:
      MPoint.show(fst)
def LI.find.go?(
  +map:Multimap(Instr),
  instrs:Instrs,
  +oname:String,
  +visited:Set
)->Find:
  match instrs:
    case instr<>+t:
      match instr:
        case At{name, +x, +y}:
          Debug.debug(Find,name,Find.show,
            Tuple{Some{Point.Point{x,y}},map}
          )
        case From{name, +dx, +dy, +froms}:
          L.If(
            Find
            Debug.trace(Bool,"trying: "++Instr.show(instr),
            Set.has2(visited,froms))
            _=>LI.find.go(map,t,oname,visited)
            _=>Find.or_else(
              Find.map(
                from=>Point.plus(from,dx,dy)
                Debug.debug(Find,froms,Find.show,
                  LI.find.go(map,Multimap.get(Instr,map,froms),oname,Set.add(visited,froms))
                )
              )
              map=>LI.find.go(map,t,oname,visited)
            )
          )
          #Debug.trace(Point.Point,name++":"++Point.show(Point.plus(from,dx,dy))++" from("++froms++":"++Point.show(from)++")",
              
          #)
        case Between{name, +as, +bs}:
          L.If(
            Find
            Debug.trace(Bool,"trying: "++Instr.show(instr),
            Bool.or(
              Set.has2(visited,as),
              Set.has2(visited,bs)
            ))
            _=>LI.find.go(map,t,oname,visited)
            _=>Find.or_else(
              LI.find.go.go(
                a=>b=>Point.middle(a,b),
                Debug.debug(Find,as,Find.show,
                  LI.find.go(map,Multimap.get(Instr,map,as),as,Set.add(visited,as))
                )
                +map=>Debug.debug(Find,bs,Find.show,
                  LI.find.go(map,Multimap.get(Instr,map,bs),bs,Set.add(visited,bs))
                )
              )
              map=>LI.find.go(map,t,oname,visited)
            )
          )
          #Debug.trace(Point.Point,name++":"++Point.show(Point.middle(a,b))++" between("++as++":"++Point.show(a)++","++bs++":"++Point.show(b)++")",
            
          #)
        case Reflect{name, +as, +bs}:
          L.If(
            Find
            Debug.trace(Bool,"trying: "++Instr.show(instr),
            Bool.or(
              Set.has2(visited,as)
              Set.has2(visited, bs)
            ))
            _=>LI.find.go(map,t,oname,visited)
            _=>Find.or_else(
              LI.find.go.go(
                a=>+b=>(b + b - a:Point),
                Debug.debug(Find,as,Find.show,
                  LI.find.go(map,Multimap.get(Instr,map,as),as,Set.add(visited,as))
                )
                +map=>Debug.debug(Find,bs,Find.show,
                  LI.find.go(map,Multimap.get(Instr,map,bs),bs,Set.add(visited,bs))
                )
              )
              map=>LI.find.go(map,t,oname,visited)
            )
          )
          #Debug.trace(Point.Point,name++":"++Point.show(Point.middle(a,b))++" reflect("++as++":"++Point.show(a)++","++bs++":"++Point.show(b)++")",
            
          #)
        case NotFeasible{name}:
          # this is a dead end
          Tuple{None{},map}
    case _:
      Tuple{None{},map}

def LI.find(self:LI,+name:String)->MPoint:
  match self:
    case LI{+instrs}:
      Pair2.fst(
        MPoint
        Multimap(Instr)
        LI.find.go(
          instrs,
          Multimap.get(Instr,instrs,name),
          name,
          Set.add(MTip{},name)
        )
      )
 
 def LI.complete.go.go(instrs:Instrs,+acc:Multimap.Multimap<Instr>)->Multimap.Multimap<Instr>:
  match instrs:
    case []:
      acc
    case At{name, x, y}<>t:
      LI.complete.go.go(t,acc)
    case From{+name, +dx, +dy, +from}<>t:
      +dx = DNat.norm(dx)
      +dy = DNat.norm(dy)

       # to alias points that have the same relative position to another one
       # a priori non necessary
      # +tname = from++DNat.show(dx)++DNat.show(dy)
      # acc = Multimap.add(
      #   Instr
      #   acc
      #   tname
      #   From{tname,DNat.neg(dx),DNat.neg(dy),name}
      # )
      # +tname = name++DNat.show(DNat.neg(dx))++DNat.show(DNat.neg(dy))
      # acc = Multimap.add(
      #   Instr
      #   acc
      #   tname
      #   From{tname,dx,dy,from}
      # )

      LI.complete.go.go(
        t,
        Multimap.add(
          Instr
          acc
          from
          From{from,DNat.neg(dx),DNat.neg(dy),name}
        )
      )
    case Between{+name, +a, +b}<>t:
      +acc = Multimap.add(
        Instr
        acc
        a
        Reflect{a,b,name}
      )
      acc = Multimap.add(
        Instr
        acc
        b
        Reflect{b,a,name}
      )

      # to alias points that are between the same pair of points
      +tname = a++"+"++b
      acc = Multimap.add(
        Instr
        acc
        tname
        From{tname,DNat.zero,DNat.zero,name}
      )
      acc = Multimap.add(
        Instr
        acc
        name
        From{name,DNat.zero,DNat.zero,tname}
      )
      +tname = b++"+"++a
      acc = Multimap.add(
        Instr
        acc
        tname
        From{tname,DNat.zero,DNat.zero,name}
      )
      acc = Multimap.add(
        Instr
        acc
        name
        From{name,DNat.zero,DNat.zero,tname}
      )

      LI.complete.go.go(
        t
        acc
      )
    case Reflect{name, a, b}<>t:
      LI.complete.go.go(t,acc)
    case NotFeasible{name}<>t:
      # should not happen at this stage
      # dead end marking happens during find
      LI.complete.go.go(t,acc)
def LI.complete.go(instrs:+List<Instrs>,acc:Multimap.Multimap<Instr>)->LI:
  match instrs:
    case []:
      LI{acc}
    case h <> t:
      LI.complete.go(t,LI.complete.go.go(h,acc))

def Instr.is_le(a:Instr,b:Instr)->Bool:
  match a b:
    case At{name, x, y} _:
      True{}
    case _ _:
      False{}
def Instrs.sort(self:Instrs)->Instrs:
  List.sort(
    Instr,
    Instr.is_le,
    self
  )
def LI.sort(self: LI)->LI:
  match self:
    case LI{instrs}:
      LI{
        Multimap.sort_nested_values(
          Instr,
          Instr.is_le,
          instrs
        )
      }

def LI.complete(li:LI)->LI:
  match li:
    case LI{+instrs}:
      LI.sort(
        LI.complete.go(
          Multimap.nested_values(Instr,instrs)
          instrs
        )
      )

def assert(
  case_name: String, needle: String,
  li: MyResult(&2, LI), expected: Point.Point
)->IO(Unit):
  IO.assert(
    MyResult(&2, MPoint),
    MyResult.show(
      &2,MPoint,
      MPoint.show
    ),
    MyResult.is_eq(&2, MPoint, MPoint.is_eq),
    "part1, test1",
    MyResult.map(
      &2,LI,
      MPoint,
      li=>LI.find(li,
        needle
      ),
      li
    ), Done{Some{expected}}
  )

def main()->IO(Unit):
  +test1 = MyResult.map(
    &2,LI,LI,LI.complete,
    LI.parse(
      #D.test1
      D.test1
    )
  )
  +data1 = MyResult.map(
    &2,LI,LI,LI.complete,
    LI.parse(
      #D.test1
      D.data1
    )
  )
  do IO<Unit>:
    IO.if(
      debug,
      _=>IO.print(MyResult.show(
        &2,LI,
        LI.show,
        test1
      )),
      _=>IO.nop
    )

    assert(
      "part1, test1", "SHOVEL",
      test1, Point.new(10185n,13797n)
    )

    assert(
      "part1, data1", "SHOVEL",
      data1, Point.new(10353n,11370n)
    )

    # TODO
    assert(
      "part2, data1", "X",
      data1, Point.new(0n, 0n)
    )