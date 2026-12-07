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

import bend-kit-regex@0.9.0.3/regex.bend as Re


type Instr is Data:
  At{name:String,x:Nat,y:Nat}
  From{name:String,dx:DNat.DNat,dy:DNat.DNat,from:String}
  Between{name:String,a:String,b:String}
  # to reverse Between:
  Reflect{name:String,a:String,b:String}

def Instr.default()->Instr:
  At{"INVALID",0n,0n}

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

def MInstr()->Data:
  Maybe<&2,Instr>
def MInstrs()->Data:
  +List<MInstr>
def Instrs()->Data:
  +List<Instr>
# LocationInstructions
type LI is Data:
  LI{instrs:Map<&2,Instrs>}

type Pats is Data:
  Pats{
    is_at:Re.Regex,
    is_from:Re.Regex,
    is_between:Re.Regex
  }

def MRegex()->Data:
  Maybe<&2,Re.Regex>

def Pats.new()->Maybe<&2,Pats>:
  do Maybe<&2,Pats>:
    is_at: Re.Regex <-
        Re.compile("^([A-Z]+) is at (\\d+),(\\d+)$")
    is_from: Re.Regex <-
      Debug.trace(
        MRegex
        "parsed is_at"
        Re.compile("^([A-Z]+) is (\\+|-)(\\d+),(\\+|-)(\\d+) from ([A-Z]+)$")
      )
    is_between: Re.Regex <-
      Debug.trace(
        MRegex
        "parsed is_from"
        Re.compile("^([A-Z]+) is between ([A-Z]+) and ([A-Z]+)$")
      )
    return Debug.trace(
      Pats
      "parsed is_between"
      Pats{is_at,is_from,is_between}
    )

def Span.show(m:Re.Span)->String:
  match m:
    case Re.Span{start, end}:
      U32.show(start)++"-"++U32.show(end)

def Match()->Data:
  List<&2, Maybe<&2, Re.Span>>
def Match.show(self:Match)->String:
  List.show(
    &2,
    Maybe<&2,Re.Span>
    Maybe.show(
      &2
      Re.Span
      Span.show
    )
    self
  )
def MMatch()->Data:
  Maybe<&2,Match>
def MMatches()->Data:
  +List<MMatch>

def Span.get(self:Re.Span,s:String)->String:
  match self:
    case Re.Span{+start, end}:
      String.take(
        String.drop(s,U32.to_nat(start))
        U32.to_nat((end - start:U32))
      )
def Instr.At.from(+s:String,m:MMatch)->MInstr:
  match m:
    case Some{[Some{a},Some{b},Some{c},Some{d}]}:
      Some{At{
        Span.get(b,s),
        Nat.parse(Span.get(c,s)),
        Nat.parse(Span.get(d,s))
      }}
    case _:
      None{}
def Instr.From.from(+s:String,+m:MMatch)->MInstr:
  match m:
    case Some{[Some{a},Some{b},Some{c},Some{d},Some{e},Some{f},Some{g}]}:
      Some{From{
        Span.get(b,s),
        DNat.DNat{String.eq(Span.get(c,s),"-"),Nat.parse(Span.get(d,s))},
        DNat.DNat{String.eq(Span.get(e,s),"-"),Nat.parse(Span.get(f,s))},
        Span.get(g,s)
      }}
    case _:
      Debug.trace(MInstr,"failed to parse "++Maybe.show(&2,Match,Match.show,m),
       None{}
      )
def Instr.Between.from(+s:String,m:MMatch)->MInstr:
  match m:
    case Some{[Some{a},Some{b},Some{c},Some{d}]}:
      Some{Between{
        Span.get(b,s),
        Span.get(c,s),
        Span.get(d,s)
      }}
    case _:
      None{}
def parse(pats:Pats,+s:String)->MInstr:
  match pats:
    case Pats{is_at, is_from, is_between}:
      Maybe.or(
        &2
        Instr
        Instr.At.from(s,Re.find(is_at,s))
        Maybe.or(
          &2
          Instr
          Instr.From.from(s,Re.find(is_from,s))
          Instr.Between.from(s,Re.find(is_between,s))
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

def to_map(instrs:MInstrs,+acc:Map<&2,Instrs>)->Map<&2,Instrs>:
  match instrs:
    case []:
      acc
    case Some{+h} <> t:
      to_map(
        t,
        Map.set(
          &2,
          Instrs,
          acc,
          Instr.name(h),
          h<>Map.get2(Instrs,acc,[],Instr.name(h))
        )
      )
    case _ <> t:
      to_map(t,acc)
def LI.parse(s:String)->Maybe<&2,LI>:
  do Maybe<&2,LI>:
  pats: Pats <- Pats.new()
  +parsed: MInstrs = LI.read.go(
    pats
    Debug.trace(
      Strings
      "split"
      String.tcsplit(s,'\n')
    )
    []
  )
  return Debug.trace(
    LI
    List.show(
      &2,
      MInstr
      Maybe.show(
        &2
        Instr
        Instr.show
      )
      parsed
    ),
    LI{to_map(parsed,MTip{})}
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
      "LI{"++List.show(
      &2,
      Instrs
      Instrs.show
      Map.values(&2,Instrs,instrs)
    )++"}"

def MPoint()->Data:
  Maybe<&2,Point.Point>
def LI.find.go.go(
  f:Point.Point->Point.Point->Point.Point,
  a:MPoint,b:MPoint
)->MPoint:
  match a b:
    case Some{a} Some{b}:
      Some{f(a,b)}
    case _ _:
      None{}
def Maybe.or2(
  a
  A:Kind(a)
  m:Maybe<a,A>
  f:Unit->Maybe<a,A>
)->Maybe<a,A>:
  match m:
    case None{}:
      f(Unit{})
    case Some{value}:
      Some{value}
def LI.find.go?(+map:Map<&2,Instrs>,instrs:Instrs,+oname:String,+visited:Set)->MPoint:
  match instrs:
    case instr<>+t:
      match instr:
        case At{name, +x, +y}:
          Some{
            Debug.trace(Point.Point,name++":"++Nat.show(x)++","++Nat.show(y),
              Point.Point{x,y}
            )
          }
        case From{name, +dx, +dy, +froms}:
          L.If(
            MPoint
            Set.has2(visited,froms)
            _=>LI.find.go(map,t,oname,visited)
            _=>Maybe.or2(
              &2,
              Point.Point,
              Maybe.map(
                &2
                Point.Point
                Point.Point
                from=>Point.plus(from,dx,dy)
                Debug.trace(Maybe<&2,Point.Point>,froms,
                  LI.find.go(map,Map.get2(Instrs,map,[],froms),oname,Set.add(visited,froms))
                )
              )
              _=>LI.find.go(map,t,oname,visited)
            )
          )
          #Debug.trace(Point.Point,name++":"++Point.show(Point.plus(from,dx,dy))++" from("++froms++":"++Point.show(from)++")",
              
          #)
        case Between{name, +as, +bs}:
          L.If(
            MPoint
            Bool.or(
              Set.has2(visited,as),
              Set.has2(visited,bs)
            )
            _=>LI.find.go(map,t,oname,visited)
            _=>Maybe.or2(
              &2
              Point.Point
              LI.find.go.go(
                a=>b=>Point.middle(a,b),
                Debug.trace(MPoint,as,
                  LI.find.go(map,Map.get2(Instrs,map,[],as),as,Set.add(visited,as))
                )
                Debug.trace(MPoint,bs,
                  LI.find.go(map,Map.get2(Instrs,map,[],bs),bs,Set.add(visited,bs))
                )
              )
              _=>LI.find.go(map,t,oname,visited)
            )
          )
          #Debug.trace(Point.Point,name++":"++Point.show(Point.middle(a,b))++" between("++as++":"++Point.show(a)++","++bs++":"++Point.show(b)++")",
            
          #)
        case Reflect{name, +as, +bs}:
          L.If(
            MPoint
            Bool.or(
              Set.has2(visited,as)
              Set.has2(visited, bs)
            )
            _=>LI.find.go(map,t,oname,visited)
            _=>Maybe.or2(
              &2
              Point.Point
              LI.find.go.go(
                a=>+b=>(b + b - a:Point),
                Debug.trace(MPoint,as,
                  LI.find.go(map,Map.get2(Instrs,map,[],as),as,Set.add(visited,as))
                )
                Debug.trace(MPoint,bs,
                  LI.find.go(map,Map.get2(Instrs,map,[],bs),bs,Set.add(visited,bs))
                )
              )
              _=>LI.find.go(map,t,oname,visited)
            )
          )
          #Debug.trace(Point.Point,name++":"++Point.show(Point.middle(a,b))++" reflect("++as++":"++Point.show(a)++","++bs++":"++Point.show(b)++")",
            
          #)
    case _:
      None{}

def LI.find(self:LI,+name:String)->MPoint:
  match self:
    case LI{+instrs}:
      LI.find.go(instrs,Map.get2(Instrs,instrs,[],name),name,Set.add(MTip{},name))
  #Point.Point{0n,0n}
 
 def LI.complete.go.go(instrs:Instrs,+acc:Map<&2,Instrs>)->Map<&2,Instrs>:
  match instrs:
    case []:
      acc
    case At{name, x, y}<>t:
      LI.complete.go.go(t,acc)
    case From{name, dx, dy, +from}<>t:
        LI.complete.go.go(
          t,
          Map.set(
            &2
            Instrs
            acc
            from
            From{from,DNat.neg(dx),DNat.neg(dy),name}<>Map.get2(
              Instrs
              acc
              []
              from
            )
          )
        )
    case Between{+name, +a, +b}<>t:
      +acc = Map.set(
        &2
        Instrs
        acc
        a
        Reflect{a,b,name}<>Map.get2(
          Instrs
          acc
          []
          a
        )
      )
      acc = Map.set(
        &2
        Instrs
        acc
        b
        Reflect{b,a,name}<>Map.get2(
          Instrs
          acc
          []
          b
        )
      )
      LI.complete.go.go(
        t
        acc
      )
    case Reflect{name, a, b}<>t:
      LI.complete.go.go(t,acc)
def LI.complete.go(instrs:+List<Instrs>,acc:Map<&2,Instrs>)->LI:
  match instrs:
    case []:
      LI{acc}
    case h <> t:
      LI.complete.go(t,LI.complete.go.go(h,acc))
      
def LI.complete(li:LI)->LI:
  match li:
    case LI{+instrs}:
      LI.complete.go(
        Map.values(&2,Instrs,instrs)
        instrs
      )
def MPoint.show(self:MPoint)->String:
  Maybe.show(&2,Point.Point,Point.show,self)
def main()->IO(Unit):
  +li = Maybe.map(
    &2
    LI
    LI
    LI.complete
    LI.parse(D.data1)
  )
  do IO<Unit>:
    IO.print(Maybe.show(
      &2,
      LI,
      LI.show,
      li
    ))
    
    IO.print(Maybe.show(
      &2,
      MPoint,
      MPoint.show,
      Maybe.map(
        &2
        LI,
        MPoint
        li=>LI.find(li,
          #"SHOVEL"
          "X"
        )
        li
      )
    ))