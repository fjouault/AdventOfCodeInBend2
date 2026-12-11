import Base
import ./MyResult.bend as MyResult
import Maybe.bend as Maybe

import bend-kit-regex@0.9.0.3/regex.bend as Re

def MyResult(-A: Data)->Data:
  MyResult.MyResult(&2,A)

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
)->MyResult(Match):
  match re:
    case Regex{re,res}:
      Maybe.ok_or(
        &2,&2,String,Match,
        Re.find(re,s),
        "failed to parse input "++
        String.quote(s)++
        " with regex "++String.quote(res)
      )

def Span.get(self:Re.Span,s:String)->String:
  match self:
    case Re.Span{+start, end}:
      String.take(
        String.drop(s,U32.to_nat(start))
        U32.to_nat((end - start:U32))
      )

def compile(+s: String)->MyResult(Regex):
  MyResult.map(
    &2,Re.Regex,Regex,
    re=>Regex{re,s},
    Maybe.ok_or(
      &2,&2,String,Re.Regex,
      Re.compile(s),
      "failed to parse regex: "++s
    )
  )