# https://adventofcode.com/2026/day/8

import Base
import AoC-202608-data.bend as D
import ./MyResult.bend as MyResult
import ./Maybe.bend as Maybe
import ./Re.bend as Re
import ./String.bend as String
import ./Nat.bend as Nat
import ./IO.bend as IO

def MyResult(-a: Quant, -A: Kind(a))->Kind(a):
  MyResult.MyResult(a, A)

type Problem is Data:
  Problem{seed:String,start:Nat,length:Nat}

def Problem.seed(self:Problem)->String:
  match self:
    case Problem{seed, start, length}:
      seed

def Problem.show(self: Problem)->String:
  match self:
    case Problem{seed, start, length}:
      "Problem{"++seed++","++Nat.show(start)++
      ","++Nat.show(length)++"}"

def parse.go.go(
  +s: String, m: Re.Match
)->MyResult(&2,Problem):
  match m:
    case [_,Some{seed},Some{start},Some{length}]:
      do MyResult<&2,Problem>:
        start: Nat <- Nat.parser(
          Re.Span.get(start,s)
        )
        length: Nat <- Nat.parser(
          Re.Span.get(length,s)
        )
      Done{Problem{
        Re.Span.get(seed,s),
        start,
        length
      }}
    case _:
      Fail{""}

def parse.go(
  regex: Re.Regex,
  +s: String
)->MyResult(&2,Problem):
  do MyResult<&2,Problem>:
    m: Re.Match <- Re.find(regex,s)
    parse.go.go(s,m)

def parse(
  regex:MyResult(&2,Re.Regex),
  s: String
)->MyResult(&2,Problem):
  do MyResult<&2,Problem>:
    regex: Re.Regex <- regex
    parse.go(regex, s)

def expand?(fuel:Nat,+s:String,+n: Nat)->String:
  match fuel:
    case 0n:
      s
    case 1n+fuelp:
      expand(
        fuelp,
        s ++ String.reverse(
          String.take(String.drop(s, n), 1n+n)
        ),
        1n+n
      )

def Problem.exec(self: Problem)->String:
  match self:
    case Problem{seed, start, length}:
      s = expand(111n,seed,0n)
      String.take(String.drop(
        s,(start - 1n:Nat)
      ),length)

def wrap.go?(
  s:String,
  +len:Nat,
  n:Nat,
  cur:String,
  acc:String.s
)->String.s:
  match s n:
    case SNil{} _:
      cur<>acc
    case SCon{c, cs} 0n:
      wrap.go(
        s,len,len,"",String.reverse(cur)<>acc
      )
    case SCon{c, cs} 1n+p:
      wrap.go(cs,len,p,SCon{c,cur},acc)

def wrap(self:String,+len:Nat)->String.s:
  List.reverse(
    &2,String,wrap.go(self,len,len"",[])
  )

def assert(
  regex: MyResult(&2, Re.Regex),
  case_name: String,
  data: String,
  part2: Bool,
  expected: String
)->IO(Unit):
  IO.assert(
    MyResult(&2, String),
    MyResult.show(
      &2,String,
      x=>x
    ),
    MyResult.is_eq(
      &2, String, String.eq
    ),
    case_name,
    MyResult.map(
      &2,Problem,String,
      Problem.exec,
      parse(regex, data)
    ), Done{expected}
  )

def main()->IO(Unit):
  +regex: MyResult(&2,Re.Regex) =
    Re.compile("^Seed: ([a-z]+)
Password start: (\\d+)
Password length: (\\d+)$")
  do IO<Unit>:
    assert(
      regex, "part1, test1",
      D.test1, False{}, "dceacbed"
    )
    assert(
      regex, "part1, data1",
      D.data1, False{}, "dqgcpfcbfqgcbvdq"
    )
    
    # TODO
    assert(
      regex, "part2, test1",
      D.test1, True{}, "edebcaac"
    )
    IO.print(MyResult.show(
      &2,String.s,
      List.show(&2,String,x=>x),
      MyResult.map(
        &2,Problem,
        String.s,
        p=>
          # wrap(
            +a = expand(700n,Problem.seed(p),0n)
            [a++":"++Nat.show(String.length(a))]
          # ,74n),
        parse(regex,D.test1)
      )
    ))
    # part2: seed+=100000000000000n