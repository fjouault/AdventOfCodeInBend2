import Base
import ./AoC-202611-data.bend as D
import ./DNat.bend as DNat
import ./MyResult.bend as MyResult
import ./Re.bend as Re
import ./String.bend as String
import ./List.bend as List
import ./lib.bend as L
import ./Nat.bend as Nat
import ./debug.bend as Debug
import ./Explorer.bend as Explorer
import ./Set.bend as Set

def DNat()->Data:
  DNat.DNat

def MyResult(-a: Quant,-A: Kind(a))->Kind(a):
  MyResult.MyResult(a,A)

type Cond is Data:
  CLT{n: DNat}
  CGT{n: DNat}
  CAll{}

def Cond.from_match(
  +s: String,
  m: Re.Match,
)->MyResult(&2,Cond):
  match m:
    case [Some{+op},Some{+n}]:
      do MyResult<&2,Cond>:
        +n: DNat <- DNat.parse(Re.Span.get(n,s))
        +op: String = Re.Span.get(op,s)
        Bool.pick(
          MyResult(&2,Cond),
          String.eq(op,">"),
          Done{CGT{n}},
          Bool.pick(
            MyResult(&2,Cond),
            String.eq(op,"<"),
            Done{CLT{n}},
            Fail{
              "error: unknown operator "++
              String.quote(op)++
              " when parsing condition from "++
              Re.Match.show(m)
            }
          )
        )
    case [None{},None{}]:
      Done{CAll{}}
    case _:
      Fail{
        "error: could not parse condition from: "++
        Re.Match.show(m)
      }

def Cond.show(self: Cond)->String:
  match self:
    case CLT{n}:
      "CLT{"++DNat.show(n)++"}"
    case CGT{n}:
      "CGT{"++DNat.show(n)++"}"
    case CAll{}:
      "CAll{}"

type Instr is Data:
  AccPlus{n: DNat,cond:Cond}
  MinusAcc{n: DNat,cond:Cond}

def Instr.AccPlus.from_match(
  s: String, m: Re.Match
)->MyResult(&2,Instr):
  match s:
    case +s:
      match m:
        case _<>Some{n}<>cond:
          do MyResult<&2,Instr>:
            n: DNat <- DNat.parse(Re.Span.get(n,s))
            cond: Cond <- Cond.from_match(s,cond)
            Done{AccPlus{
              n, cond
            }}
        case _:
          Fail{
            "error parsing Instr.AccPlus from "++
            Re.Match.show(m)
          }

def Instr.MinusAcc.from_match(
  s: String, m: Re.Match
)->MyResult(&2,Instr):
  match s:
    case +s:
      match m:
        case _<>Some{n}<>cond:
          do MyResult<&2,Instr>:
            n: DNat <- DNat.parse(Re.Span.get(n,s))
            cond: Cond <- Cond.from_match(s,cond)
            Done{MinusAcc{
              n, cond
            }}
        case _:
          Fail{
            "error parsing Instr.MinusAcc from "++
            Re.Match.show(m)
          }

type Program is Data:
  Program{instrs: +List<Instr>}

def Instr.show(self: Instr)->String:
  match self:
    case AccPlus{n, cond}:
      "AccPlus{"++DNat.show(n)++","++
      Cond.show(cond)++"}"
    case MinusAcc{n, cond}:
      "MinusAcc{"++DNat.show(n)++","++
      Cond.show(cond)++"}"

def Program.show(self: Program)->String:
  match self:
    case Program{instrs}:
      List.show(
        &2, Instr, Instr.show, instrs
      )

# obsolete
def Instr.parse.go(
  +rep: Re.Regex, +rem: Re.Regex
  xs: String.s
)->+List<MyResult(&2,Re.Match)>:
  match xs:
    case []:
      []
    case +h <> t:
      MyResult.or_else(
        &2,Re.Match,
        Re.find(rep,h)
        err1=>MyResult.map_err(
          &2,Re.Match,
          err2=>err1++" AND "++err2,
          Re.find(rem,h)
        )
      )<>Instr.parse.go(rep,rem,t)

type Syntax<-A: Data> is Type:
  Syntax{
    regex: Re.Regex,
    conv: String->Re.Match->MyResult(&2,A)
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
          &2,Re.Match,A,
          Re.find(regex,s)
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

def Instr.parse(+s: String)->MyResult(&2,Instr):
  do MyResult<&2,Instr>:
    +cond: String = "(?: if acc (<|>) (-?[0-9]+))?"
    +rep: Re.Regex <- Re.compile(
      "^acc = acc \\+ (-?[0-9]+)"++cond++"$"
    )
    +rem : Re.Regex <- Re.compile(
      "^acc = (-?[0-9]+) - acc"++cond++"$"
    )
    L.If(
      MyResult(&2,Instr),
      True{}
      _=>parse_line(
        Instr,
        [
          Syntax{rep,s=>m=>Fail{"ok"}},
          Syntax{rem,s=>m=>Fail{"ok"}}
        ], s, []
      ),
      _=>Fail{String.tcjoin(
        List.map2(
          MyResult(&2,Re.Match),String,
          MyResult.show(&2,Re.Match,Re.Match.show),
          Instr.parse.go(
            rep, rem, String.tcsplit(s,'\n')
          )
        ),
        "\n"
      )}
    )

def conv(
  -A: Data, m:MyResult(&2,A)
)->MyResult(&1,A):
  match m:
    case Fail{error}:
      m
    case Done{value}:
      m

def varargs(
  -A: Data, B: Data, n: Nat,
)->Type:
  match n:
    case 0n:
      B
    case 1n+p:
      A->varargs(A,B,p)

def cons(
  -A: Data, n: Nat, m: Re.Match,
  f: varargs(
    Maybe<&2,Re.Span>, A, n
  )
)->MyResult(&2,A):
  match n:
    case 0n:
      match m:
        case []:
          Done{f()}
        case h <> t:
          Fail{"error: some groups ignored"}
    case 1n+p:
      match m:
        case []:
          Fail{"error: not enough groups"}
        case h <> t:
          cons(A,p,t,f(h))

def msyntaxes()->MyResult(&1,List<&1,Syntax<Instr>>):
  do MyResult<&1,List<&1,Syntax<Instr>>>:
    +cond: String = "(?: if acc (<|>) (-?[0-9]+))?"
    +rep: Re.Regex <- conv(
      Re.Regex, Re.compile(
        "^acc = acc \\+ (-?[0-9]+)"++cond++"$"
      )
    )
    +rem : Re.Regex <- conv(
      Re.Regex, Re.compile(
        "^acc = (-?[0-9]+) - acc"++cond++"$"
      )
    )
    Done{[
      Syntax{
        rep,
        #s=>m=>Fail{Re.Match.show(m)}
        Instr.AccPlus.from_match
      },
      Syntax{
        rem,
        #s=>m=>Fail{Re.Match.show(m)}
        Instr.MinusAcc.from_match
      }
    ]}

def MyResult_default(
  -a: Quant,
  -A: Kind(a),
  m: MyResult(a,A),
  d: A
)->A:
  match m:
    case Fail{error}:
      d
    case Done{value}:
      value

def syntaxes()->List<&1,Syntax<Instr>>:
  MyResult_default(
    &1,List<&1,Syntax<Instr>>,
    msyntaxes, []
  )

def Program.parse(
  s: String
)->MyResult(&2,Program):
  MyResult.map(
    &2,+List<Instr>,Program,
    xs=>Program{xs},
    parse_lines(
      Instr, syntaxes, s
    )
  )

def Cond.eval(self: Cond, acc: DNat)->Bool:
  match self:
    case CLT{n}:
      DNat.is_lt(acc, n)
    case CGT{n}:
      DNat.is_gt(acc, n)
    case CAll{}:
      True{}

def Instr.exec(self: Instr, acc: DNat)->DNat:
  match acc:
    case +acc:
      match self:
        case AccPlus{n, cond}:
          Bool.pick(
            DNat,
            Cond.eval(cond, acc),
            DNat.add(acc, n),
            acc
          )
        case MinusAcc{n, cond}:
          Bool.pick(
            DNat,
            Cond.eval(cond, acc),
            DNat.add(n, DNat.neg(acc)),
            acc
          )

def Program.exec.go(
  instrs: +List<Instr>, +acc: DNat
)->DNat:
  match instrs:
    case []:
      acc
    case +h <> t:
      Program.exec.go(
        t,
        Debug.trace(
          DNat,Instr.show(h)++" -> "++DNat.show(Instr.exec(h,acc)),
          Instr.exec(h, acc)
        )
      )

def Program.exec(program:Program)->DNat:
  match program:
    case Program{instrs}:
      Program.exec.go(
        instrs, DNat.from_nat(2026n)
      )

def Instr.reverse.go(
  self: Instr, acc: DNat
)->DNat.s:
 match acc:
  case +acc:
  match self:
    case AccPlus{n, +cond}:
      +pacc = (acc - n:DNat)
      List.append(
        &2,DNat,
        Bool.pick(
          DNat.s,
          Cond.eval(cond, pacc),
          [pacc],
          [
            #acc
          ]
        ),
        Bool.pick(
          DNat.s,
          Cond.eval(cond,acc),
          [],
          # Bool.pick(
          #   DNat.s,
          #   Cond.eval(cond, pacc),
            [acc],
          #   []
          # )
        )
      )
    case MinusAcc{n, +cond}:
      +pacc = (n - acc:DNat)
      List.append(
        &2,DNat,
        Bool.pick(
          DNat.s,
          Cond.eval(cond, pacc),
          [
            pacc
          ],
          [
            #acc
          ]
        ),
        Bool.pick(
          DNat.s,
          Cond.eval(cond, acc),
          [],
          # Bool.pick(
          #   DNat.s,
          #   Cond.eval(cond, pacc),
            [acc],
          #   []
          # )
        )
      )

def Instr.reverse(
  self: Instr, acc: DNat
)->DNat.s:
  +self = self
  +acc = acc
  +ret = Instr.reverse.go(self,acc)
  redone = List.map22(
    DNat,DNat,Instr,Instr.exec,
    self, ret
  )
  check: Bool = List.foldr(
    &2,Bool,Bool,Bool.and,
    List.map22(
      DNat,Bool,DNat,
      x=>y=>DNat.is_eq(DNat.norm(x),DNat.norm(y)),
      acc, redone
    ), True{}
  )
  Debug.ctrace(
    DNat.s,
    Bool.not(check),
    x=>"error redoing "++Instr.show(
      self
    )++" (src: "++DNat.s.show(ret)++", target: "++DNat.show(acc)++
      "): "++List.tcshow(
      &2,DNat,DNat.show,
      List.map22(
        DNat,DNat,Instr,i=>n=>Instr.exec(i,n),
        self, ret
      )
    ),
    ret
  )

def List_unique(
  ~A: Data, ~A.show: A->String,
  ~A.read: String->A, xs: +List<A>
)->+List<A>:
  List.map2(
    String,A,
    A.read,
    Set.to_list(
      Set.from_list(
        List.map2(
          A,String,A.show,
          xs
        )
      )
    )
  )

def Program.reverse.go(
  instrs: +List<Instr>,
  +acc: DNat.s
)->DNat.s:
  match instrs:
    case []:
      acc
    case +h <> +t:
      Program.reverse.go(
        t,
        Debug.cdebug(
          DNat.s,
          False{},
          ret=>Nat.show(List.length(&2,Instr,instrs))
          ++": "++Instr.show(h)++": "++
          Nat.show(List.tclength(&2,DNat,acc)),
          x=>Set.show(Set.from_list(List.map2(
            DNat,String,DNat.show,x
          ))),

          List_unique(
            DNat, DNat.show,
            x=>MyResult_default(
              &2,DNat,
              DNat.parse(x),DNat.zero
            ),
            List.flatMap22(
              DNat,DNat,Instr,
              Instr.reverse,
              h,
              acc
            )
          )
          # List.map2(
          #   String,DNat,
          #   x=>MyResult_default(
          #     &2,DNat,
          #     DNat.parse(x),DNat.zero
          #   ),
          #   Set.to_list(
          #     Set.from_list(
          #       List.map2(
          #         DNat,String,DNat.show,
          #         List.flatMap22(
          #           DNat,DNat,Instr,
          #           Instr.reverse,
          #           h,
          #           acc
          #         )
          #       )
          #     )
          #   )
          # )

        )
      )

def Program.reverse(
  self:Program,
  acc: DNat
)->Set:
  match self:
    case Program{instrs}:
      Set.from_list(
        List.map2(
          DNat,String,DNat.show
          Program.reverse.go(
            List.reverse(
              &2,Instr,instrs
            ),[acc]
          )
        )
      )

def main()->IO(Unit):
  +test1 = Program.parse(D.test1)
  +data1 = Program.parse(D.data1)
  do IO<Unit>:
    # IO.print(MyResult.show(
    #   &2, Instr, Instr.show,
    #   Instr.parse(D.test1)
    # ))
    
    # IO.print(D.test1)
    # IO.print(MyResult.show(
    #   &2, Program, Program.show,
    #   test1
    # ))
    
    # IO.print(MyResult.show(
    #   &2,DNat,DNat.show,
    #   MyResult.map(
    #     &2,Program,DNat,
    #     Program.exec,
    #     data1
    #   )
    # ))

    IO.print(MyResult.show(
      &2,Nat,Nat.show,
      MyResult.map(
        &2,Program,Nat,
        p=>Set.size(
          Debug.debug(
            Set,"",Set.show,
            Program.reverse(
              p,DNat.from_nat(2026n)
            )
          )
        ),
        #test1
        data1
      )
    ))