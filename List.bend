import Base
#import String.bend as String

def tcreplicate.go(-A: Data, n: Nat, +x: A, acc: +List<A>) -> +List<A>:
  match n:
    case 0n:
      acc
    case 1n+p:
      tcreplicate.go(A, p, x, x <> acc)

def tcreplicate(-A: Data, n: Nat, +x: A) -> List<&2, A>:
  tcreplicate.go(A, n, x, [])

def tcshow.go2(~a: Quant, ~A: Kind(a), ~f: A -> String, xs: List<a, A>, acc: String) -> String:
  match xs:
    case Nil{}:
      "["++acc
    case Con{h, t}:
      tcshow.go2(~a, ~A, ~f, t, f(h)++", "++acc)

def tcshow.go(~a: Quant, ~A: Kind(a), ~f: A -> String, xs: List<a, A>) -> String:
  match xs:
    case Nil{}:
      "[]"
    case Con{h, t}:
      tcshow.go2(~a, ~A, ~f, t, f(h)++"]")

def tcshow(~a: Quant, ~A: Kind(a), ~f: A -> String, xs: List<a, A>) -> String:
  tcshow.go(a,A,f,List.reverse(a,A,xs))

def map2.go(~A: Data, ~B: Data, ~f: A -> B, xs: +List<A>, acc: +List<B>) -> +List<B>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      map2.go(~A, ~B, ~f, t, f(h) <> acc)

def map2(~A: Data, ~B: Data, ~f: A -> B, xs: +List<A>) -> +List<B>:
  List.reverse(
    &2,
    B,
    map2.go(~A, ~B, ~f, xs, [])
  )

def imap2.go(
  ~A: Data, ~B: Data, ~f: Nat->A -> B,
  xs: +List<A>, acc: +List<B>, +i: Nat
) -> +List<B>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      imap2.go(
        ~A, ~B, ~f, t,
        f(i,h) <> acc, 1n+i
      )

def imap2(
  ~A: Data, ~B: Data, ~f: Nat->A -> B,
  xs: +List<A>
) -> +List<B>:
  List.reverse(
    &2,
    B,
    imap2.go(~A, ~B, ~f, xs, [], 0n)
  )

def map22.go(
  ~A: Data, ~B: Data, ~C: Data,
  ~f: C -> A -> B, +c: C, xs: +List<A>,
  acc: +List<B>
) -> +List<B>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      map22.go(
        ~A, ~B, ~C, ~f, c, t, f(c, h) <> acc
      )

def map22(
  ~A: Data, ~B: Data, ~C: Data,
  ~f: C -> A -> B, c: C, xs: +List<A>
) -> +List<B>:
  List.reverse(
    &2,
    B,
    map22.go(A, B, C, f, c, xs, [])
  )

def flatMap22.go(
  ~A: Data, ~B: Data, ~C: Data,
  ~f: C -> A -> +List<B>, +c: C, xs: +List<A>,
  acc: +List<B>
) -> +List<B>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      flatMap22.go(
        ~A, ~B, ~C, ~f, c, t,
        List.append(
          &2,B,
          List.reverse(&2,B,f(c, h)), acc
        )
      )

def flatMap22(
  ~A: Data, ~B: Data, ~C: Data,
  ~f: C -> A -> +List<B>, c: C, xs: +List<A>
) -> +List<B>:
  List.reverse(
    &2,
    B,
    flatMap22.go(A, B, C, f, c, xs, [])
  )

def product(xs: +List<Nat>, acc: Nat) -> Nat:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      product(t, (h * acc : Nat))

def sum(xs: +List<Nat>, acc: Nat) -> Nat:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      sum(t, (h + acc : Nat))

# def main()->IO(Unit):
#   do IO<Unit>:
#     IO.print(tcshow(
#       &2,String,x=>x,String.tcsplit("a b c d",' ')
#     ))

def tclength.go(
  a,A:Kind(a),xs:List<a,A>,acc:Nat
)->Nat:
  match xs:
    case []:
      acc
    case h <> t:
      tclength.go(a,A,t,1n+acc)

def tclength(a,A:Kind(a),xs:List<a,A>)->Nat:
  tclength.go(a,A,xs,0n)

def in(
  -A: Data, x: A, xs: +List<A>
)->Type:
  match xs:
    case []:
      Empty
    case h <> t:
      {x<>t==xs:+List<A>} | in(A, x, t)