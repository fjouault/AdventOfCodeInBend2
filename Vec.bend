import Base
import ./Fin.bend as Fin

import bend-lawful-stdlib@0.1.0.0/src/vec.bend as Vec

def Fin(n: Nat)->Data:
  Fin.Fin(n)

def Vec(-A: Data, n: Nat)->Data:
  Vec.Vec(A, n)


def show(
  ~A: Data, ~A.show: A->String,
  n: Nat, xs: Vec(A, n)
)->String:
  match n:
    case 0n:
      ""
    case 1n+p:
      match xs:
        case Tuple{h, t}:
          A.show(h)++", "++show(
            A, A.show, p, t
          )

def vec_of_list(
  -A: Data, n: Nat, xs: +List<A>
) -> Maybe<&2, Vec(A, n)>:
  match n xs:
    case 0n Nil{}:
      Some{Unit{}}
    case 1n+p h <> t:
      Maybe.map(
        &2, Vec(A, p), Vec(A, n),
        t=>Tuple{h, t},
        vec_of_list(A, p, t)
      )
    case _ _:
      None{}

def get(
  -A: Data, n: Nat, xs: Vec(A,n),
  i: Fin(n)
)->A:
  match n:
    case 0n:
      match i:
    case 1n+p:
      match xs i:
        case Tuple{fst, snd} Fin.FZero{}:
          fst
        case Tuple{fst, snd} Fin.FSuc{pred}:
          get(A,p,snd,pred)

def set(
  -A: Data, n: Nat, xs: Vec(A, n),
  i: Fin(n), v: A
)->Vec(A, n):
  match n:
    case 0n:
      match i:
    case 1n+p:
      match xs i:
        case Tuple{fst, snd} Fin.FZero{}:
          Tuple{v, snd}
        case Tuple{fst, snd} Fin.FSuc{pred}:
          Tuple{
            fst,
            set(A, p, snd, pred, v)
          }

def replicate(
  -A: Data, n: Nat, +x: A
)->Vec(A, n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      Tuple{x, replicate(A, p, x)}

def to_list(
  -A: Data, n: Nat, xs: Vec(A,n)
)->+List<A>:
  match n:
    case 0n:
      []
    case 1n+p:
      match xs:
        case Tuple{fst, snd}:
          fst<>to_list(A, p, snd)

def Nat_le(a: Nat, b: Nat)->Type:
  match a b:
    case 0n 0n:
      Unit
    case 0n 1n+p:
      Unit
    case 1n+p 0n:
      Empty
    case 1n+p 1n+p2:
      Nat_le(p, p2)

def Fin_suc(
  n: Nat, i: Fin(n),
)->Fin(n):
  match n:
    case 0n:
      match i:
    case 1n+p:
      match p i:
        case 0n _:
          Fin.FZero{}
        case 1n+p2 Fin.FZero{}:
          Fin.FSuc{i}
        case 1n+p2 Fin.FSuc{pred}:
          Fin.FSuc{Fin_suc(1n+p2, pred)}

def Nat.add.plus_suc(
  a: Nat, b: Nat
)->{1n+(a + b:Nat)==(a+1n+b:Nat):Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %Nat.add.plus_suc(p,b) : {2n+Nat.add(p, b) == 1n+_ : Nat}
      {==}

def Nat.pred(n:Nat)->Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def qmap_with.go.lemma(
  +len: Nat, +p: Nat, +i: Fin(len),
  q: {len == Nat.add(Fin.to_nat(len, i), 2n+p) : Nat}
) -> {len == Nat.add(Fin.to_nat(len, Fin_suc(len, i)), 1n+p) : Nat}:
  match len:
    case 0n:
      match i:
    case 1n+p2:
      match p2:
        case 0n:
          match i:
            case Fin.FZero{}:
              e : Empty = %q : Nat_le(_, 1n)
                Unit{}
              Empty.absurd({1n == Nat.add(Fin.to_nat(1n, Fin_suc(1n, Fin.FZero{})), 1n+p) : Nat}, e)
            case Fin.FSuc{pred}:
              Empty.absurd({1n == 1n+p : Nat}, pred)
        case 1n+p3:
          match i:
            case Fin.FZero{}:
              q
            case Fin.FSuc{pred}:
              Equal.cong(
                Nat, Nat, x => 1n+x,
                1n+p3,
                Nat.add(Fin.to_nat(1n+p3, Fin_suc(1n+p3, pred)), 1n+p),
                qmap_with.go.lemma(
                  1n+p3, p, pred,
                  Equal.cong(
                    Nat, Nat, Nat.pred,
                    2n+p3,
                    1n+Nat.add(Fin.to_nat(1n+p3, pred), 2n+p),
                    q
                  )
                )
              )

def map_with.go(
  ~K: Data, ~E: K -> Nat -> Data,
  ~A: K -> Data, ~B: K -> Data,
  ~f: @k:K -> @len:Nat -> E(k, len)
    -> Fin(len) -> A(k) -> B(k),
  +k: K, +len: Nat, n: Nat, +i: Fin(len),
  q: {len == (Fin.to_nat(len, i) + n:Nat):Nat},
  self: Vec(A(k), n), +e: E(k, len)
)->Vec(B(k), n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      match p:
        case 0n:
          match self:
            case Tuple{h, Unit{}}:
              Tuple{f(k, len, e, i, h), Unit{}}
        case 1n+p2:
          match self:
            case Tuple{h, t}:
              Tuple{
                f(k, len, e, i, h),
                map_with.go(
                  K, E, A, B, f, k, len, p,
                  Fin_suc(len, i),
                  qmap_with.go.lemma(
                    len, p2, i, q
                  ), t, e
                )
              }

def map_with(
  ~K: Data, ~E: K -> Nat -> Data,
  ~A: K -> Data, ~B: K -> Data,
  ~f: @k:K -> @len:Nat -> E(k, len)
    -> Fin(len) -> A(k) -> B(k),
  +k: K, +n: Nat, self: Vec(A(k), n),
  +e: E(k, n)
)->Vec(B(k), n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      map_with.go(
        K, E, A, B, f, k, n, n,
        Fin.FZero{}, {==}, self, e
      )
