import Base
import ./List.bend as List

law List_append.id_r:
  for -A: Data
  for xs: +List<A>
  {xs == List.append(&2, A, xs, []) : +List<A>}

def List_append.id_r(A, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      %List_append.id_r(A, t) : {h <> t == h <> _ : List<&2, A>}
      {==}

law tcreplicateEqReplicate:
  for -A: Data
  for n: Nat
  for +x: A
  {List.replicate(A, n, x) == List.tcreplicate(A, n, x) : +List<A>}

def tcreplicateEqReplicate.lemma(
  -A: Data,
  n: Nat,
  x: A,
  acc: +List<A>
) -> {x <> List.tcreplicate.go(A, n, x, acc) == List.tcreplicate.go(A, n, x, x <> acc) : +List<A>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +y = x
      tcreplicateEqReplicate.lemma(A, p, y, y <> acc)

def tcreplicateEqReplicate(A, n, x):
  match n:
    case 0n:
      {==}
    case 1n++p:
      %tcreplicateEqReplicate.lemma(A, p, x, []) : {x <> List.replicate(A, p, x) == _ : List<&2, A>}
      %tcreplicateEqReplicate(A, p, x) : {x <> List.replicate(A, p, x) == x <> _ : List<&2, A>}
      {==}

law tcshowEqShow:
  for -A: Data
  for f: A -> String
  for xs: +List<A>
  {List.show(&2, A, f, xs) == List.tcshow(&2, A, f, xs) : String}


def tcshowEqShow.lemma(
  -A: Data,
  f: A -> String,
  t: +List<A>,
  x: A,
  acc: +List<A>
) -> {List.tcshow.go2(&2, A, f, acc, String.append(f(x), List.show.go(&2, A, f, t))) == List.tcshow.go(&2, A, f, List.reverse.go(&2, A, t, x <> acc)) : String}:
  match t:
    case Nil{}:
      {==}
    case Con{y, r}:
      tcshowEqShow.lemma(A, f, r, y, x <> acc)

def tcshowEqShow(A, f, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      tcshowEqShow.lemma(A, f, t, h, [])
