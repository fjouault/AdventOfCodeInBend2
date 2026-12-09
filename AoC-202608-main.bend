import Base
import AoC-202608-data.bend as D
import ./MyResult.bend as MyResult
import Maybe.bend as Maybe
import Re.bend as Re
import String.bend as String

def MyResult()->Data->Data:
  MyResult.MyResult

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

def Nat.parse(+s: String)->MyResult(Nat):
  Maybe.ok_or(
    &2,&2,String,Nat,
    Nat.read(s)
    "failed to parse into Nat: "++String.quote(s)
  )

def parse.go.go(+s: String, m: Re.Match)->MyResult(Problem):
  match m:
    case [_,Some{seed},Some{start},Some{length}]:
      do MyResult<Problem>:
        start: Nat <- Nat.parse(
          Re.Span.get(start,s)
        )
        length: Nat <- Nat.parse(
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
)->MyResult(Problem):
  do MyResult<Problem>:
    m: Re.Match <- Re.find(regex,s)
    parse.go.go(s,m)

def parse(
  regex:MyResult(Re.Regex),
  s: String
)->MyResult(Problem):
  do MyResult<Problem>:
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

def main()->IO(Unit):
  +regex: MyResult(Re.Regex) =
    Re.compile("^Seed: ([a-z]+)
Password start: (\\d+)
Password length: (\\d+)$")
  do IO<Unit>:
    IO.print(MyResult.show(
      String,
      x=>x,
      MyResult.map(
        Problem,
        String,
        Problem.exec,
        parse(regex,D.data1)
      )
    ))
    IO.print(MyResult.show(
      String.s,
      List.show(&2,String,x=>x),
      MyResult.map(
        Problem,
        String.s,
        p=>wrap(expand(150n,Problem.seed(p),0n),74n),
        parse(regex,D.test1)
      )
    ))
    # part2: seed+=100000000000000n