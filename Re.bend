import Base
import ./MyResult.bend as MyResult
import ./Maybe.bend as Maybe
import ./List.bend as List
import ./Pair2.bend as Pair2
import ./String.bend as String
# import ./debug.bend as Debug

import bend-kit-regex@0.9.0.3/regex.bend as Re

def MyResult(-a: Quant, -A: Kind(a))->Kind(a):
  MyResult.MyResult(a,A)

def Pair2(-A: Data, -B: Data)->Data:
  Pair2.Pair2(A, B)

def Span()->Data:
  Re.Span

def Span.new(start:U32,end:U32)->Span:
  Re.Span{start,end}

def Span.start(self:Span)->U32:
  match self:
    case Re.Span{start, end}:
      start

def Span.end(self:Span)->U32:
  match self:
    case Re.Span{start, end}:
      end

def Span.show(m:Re.Span)->String:
  match m:
    case Re.Span{start, end}:
      U32.show(start)++"-"++U32.show(end)

type Regex is Data:
  Regex{regex:Re.Regex,s:String}
#def Regex()->Data:
#  Re.Regex

def Match()->Data:
  List<&2, Maybe<&2, Re.Span>>

def Match.show(self:Match)->String:
  Maybe.s.show(
    Re.Span
    Span.show
    self
  )

def find(
  re: Regex,
  +s: String
)->MyResult(&2,Match):
  match re:
    case Regex{re,res}:
      Maybe.ok_or(
        &2,&2,String,Match,
        Re.find(re,s),
        "failed to parse input "++
        String.quote(s)++
        " with regex "++String.quote(res)
      )

def Match2()->Data:
  List<&2, Maybe<&2, String>>

def Match2.show(self: Match2)->String:
  Maybe.s.show(
    String
    x=>x
    self
  )

def Span.get(self:Re.Span,s:String)->String:
  match self:
    case Re.Span{+start, end}:
      String.tctake(
        String.drop(s,U32.to_nat(start))
        U32.to_nat((end - start:U32))
      )

def find2.go(m: Match, +s: String)->Match2:
  match m:
    case []:
      []
    case Some{h} <> t:
      Some{Span.get(h,s)}<>find2.go(t,s)
    case None{}<>t:
      None{}<>find2.go(t,s)

def find2(
  re: Regex,
  +s: String
)->MyResult(&2,Match2):
  do MyResult<&2,Match2>:
    m: Match <- find(re, s)
    return find2.go(m,s)

def Match.shift(
  ms: Match, +offset: U32
)->Match:
  match ms:
    case []:
      []
    case Some{Re.Span{start,end}} <> t:
      Some{Re.Span{
        (start + offset:U32),
        (end + offset:U32)
      }}<>Match.shift(t, offset)
    case h <> t:
      h<>Match.shift(t, offset)
  # List.map2(
  #   Maybe<&2,Re.Span>,Maybe<&2,Re.Span>,
  #   a,
  #   ms
  # )

def find_all.go(
  fuel: Nat,
  +re: Regex,
  +s: String,
  m: MyResult(&2,Match),
  +index: Nat,
  acc: +List<Pair2(Match,String)>
)->+List<Pair2(Match,String)>:
  match fuel:
    case 0n:
      List.reverse(
        &2, Pair2(Match,String), acc
      )
    case 1n+fuelp:
      match m:
        case Done{Some{Re.Span{start,+end}}<>t}:
          +endn = U32.to_nat(end)
          +ns: String = String.drop(
            s, endn
          )
          find_all.go(
            fuelp, re, ns,
            find(re,ns),
            (index + endn:Nat)
            Tuple{
              #Match.shift(
                Some{Re.Span{start,end}}<>t,
                #U32.from_nat(index)
              #),
              s
            }<>acc
          )
        case _:
          List.reverse(
            &2, Pair2(Match,String), acc
          )

def find_all(
  +re: Regex,
  +s: String
)->+List<Match>:
  List.map2(
    Pair2(Match,String),Match,
    Pair2.fst(Match,String),
    find_all.go(
      String.length(s),re,s,
      find(re,s),0n,[]
    )
  )

def find2.go.uncurried(
  p: Pair2(Match,String)
)->Match2:
  match p:
    case Tuple{m, s}:
      find2.go(m,s)

def find_all2(
  +re: Regex,
  +s: String
)->+List<Match2>:
  List.map2(
    Pair2(Match,String),Match2,
    find2.go.uncurried,
    #   Pair2.fst(Match,String,ms),
    #   Pair2.snd(Match,String,ms)
    # )
    # Debug.debug(
    #   +List<Pair2(Match,String)>,"",
    #   List.show(
    #     &2,Pair2(Match,String),
    #     Pair2.show(Match,String,Match.show,x=>x)
    #   ),
      find_all.go(
        String.length(s),re,s,find(re,s),0n,[]
      )
    # )
  )

def compile(+s: String)->MyResult(&2,Regex):
  MyResult.map(
    &2,Re.Regex,Regex,
    re=>Regex{re,s},
    Maybe.ok_or(
      &2,&2,String,Re.Regex,
      Re.compile(s),
      "failed to parse regex: "++s
    )
  )

type Syntax<-A: Data> is Type:
  Syntax{
    regex: Regex,
    conv: String->Match->MyResult(&2,A)
  }

def parse_line(
  -A: Data,
  syntaxes: List<&1,Syntax<A>>,
  +s: String,
  errors: +List<String>
)->MyResult(&2,A):
  match syntaxes:
    case []:
      Fail{String.tcjoin(errors," AND ")}
    case Syntax{regex,conv} <> t:
      MyResult.or_else(
        &2,A,
        MyResult.bind(
          &2,Match,A,
          find(regex,s)
          conv(s),
        ),
        err=>parse_line(A,t,s,err<>errors)
      )

def parse_lines.go(
  ~A: Data,
  ~syntaxes: List<&1,Syntax<A>>,
  xs: +List<String>,
  acc: +List<A>
)->MyResult(&2,+List<A>):
  match xs:
    case []:
      Done{List.reverse(&2 A, acc)}
    case h <> t:
      do MyResult<&2,+List<A>>:
        h: A <- parse_line(
          A, syntaxes, h, []
        )
        parse_lines.go(
          A, syntaxes, t,
          h <> acc
        )

def parse_lines(
  ~A: Data,
  ~syntaxes: List<&1,Syntax<A>>,
  s: String
)->MyResult(&2,+List<A>):
  parse_lines.go(
    A, syntaxes, String.tcsplit(s, '\n'), []
  )