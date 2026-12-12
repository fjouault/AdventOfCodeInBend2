import Base
import ./String.bend as String
import ./lib.bend as L
import CharProofs.bend as Char
import Bool.bend as Bool

law String_append.id_r:
  for s: String
  {s == String.append(s, "") : String}

def String_append.id_r(s):
  match s:
    case SNil{}:
      {==}
    case SCon{c, cs}:
      %String_append.id_r(cs) : {SCon{c, cs} == SCon{c, _} : String}
      {==}

law splitEqTcsplit:
  for s: String
  for +sep: Char
  {String.split(s, sep) == String.tcsplit(s, sep) : +List<String>}

law joinEqTcJoin:
  for s: +List<String>
  for sep: String
  {String.join(s, sep) == String.tcjoin(s, sep) : String}

def pre(p: String, r: List<&2, String>) -> List<&2, String>:
  match r:
    case Nil{}:
      [p]
    case Con{h, t}:
      String.append(p, h) <> t

law app_rev:
  for +s: String
  for +a: String
  for +b: String
  {String.reverse.go(s, String.append(a, b)) == String.append(String.reverse.go(s, a), b) : String}

def app_rev(s, a, b):
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      app_rev(t, SCon{h, a}, b)

law rev_rev:
  for +xs: List<&2, String>
  for +acc: List<&2, String>
  {List.reverse.go(&2, String, acc, xs) == List.reverse.go(&2, String, List.reverse.go(&2, String, xs, acc), []) : List<&2, String>}

def rev_rev(xs, acc):
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      rev_rev(t, h <> acc)

law pre_fin:
  for b: Bool
  for r: List<&2, String>
  for c: Char
  {String.split.fin(c, r, b) == pre("", String.split.fin(c, r, b)) : List<&2, String>}

def pre_fin(b, r, c):
  match b:
    case True{}:
      {==}
    case False{}:
      match r:
        case Nil{}:
          {==}
        case Con{h, t}:
          {==}

law pre_split:
  for s: String
  for +sep: Char
  {String.split(s, sep) == pre("", String.split(s, sep)) : List<&2, String>}

def pre_split(s, sep):
  match s:
    case SNil{}:
      {==}
    case SCon{+h, t}:
      pre_fin(Char.is_eq(h, sep), String.split(t, sep), h)

law push_pre:
  for +r: List<&2, String>
  for +cur: String
  for +c: Char
  {pre(String.reverse(cur), String.split.push(c, r)) == pre(String.reverse.go(cur, SCon{c, SNil{}}), r) : List<&2, String>}

def push_pre(r, cur, c):
  match r:
    case Nil{}:
      %app_rev(cur, "", SCon{c, SNil{}}) : {[_] == [String.reverse.go(cur, SCon{c, SNil{}})] : List<&2, String>}
      {==}
    case Con{+h, t}:
      %app_rev(cur, SCon{c, SNil{}}, h) : {String.append(String.reverse(cur), SCon{c, h}) <> t == _ <> t : List<&2, String>}
      %app_rev(cur, "", SCon{c, h}) : {_ <> t == String.reverse.go(cur, SCon{c, h}) <> t : List<&2, String>}
      {==}

law split_step:
  for b: Bool
  for +cs: String
  for +acc: List<&2, String>
  for +cur: String
  for +c: Char
  for +sep: Char
  for ih1: {List.reverse.go(&2, String, pre(String.reverse(""), String.split(cs, sep)), String.reverse(cur) <> acc) == String.tcsplit.go(cs, String.reverse(cur) <> acc, "", sep) : List<&2, String>}
  for ih2: {List.reverse.go(&2, String, pre(String.reverse(SCon{c, cur}), String.split(cs, sep)), acc) == String.tcsplit.go(cs, acc, SCon{c, cur}, sep) : List<&2, String>}
  {List.reverse.go(&2, String, pre(String.reverse(cur), String.split.fin(c, String.split(cs, sep), b)), acc) == L.If(List<&2, String>, b, _ => String.tcsplit.go(cs, String.reverse(cur) <> acc, "", sep), _ => String.tcsplit.go(cs, acc, SCon{c, cur}, sep)) : List<&2, String>}

def split_step(b, cs, acc, cur, c, sep, ih1, ih2):
  match b:
    case True{}:
      %ih1 : {List.reverse.go(&2, String, String.split(cs, sep), String.append(String.reverse(cur), "") <> acc) == _ : List<&2, String>}
      %pre_split(cs, sep) : {List.reverse.go(&2, String, String.split(cs, sep), String.append(String.reverse(cur), "") <> acc) == List.reverse.go(&2, String, _, String.reverse(cur) <> acc) : List<&2, String>}
      %String_append.id_r(String.reverse(cur)) : {List.reverse.go(&2, String, String.split(cs, sep), _ <> acc) == List.reverse.go(&2, String, String.split(cs, sep), String.reverse(cur) <> acc) : List<&2, String>}
      {==}
    case False{}:
      %ih2 : {List.reverse.go(&2, String, pre(String.reverse(cur), String.split.push(c, String.split(cs, sep))), acc) == _ : List<&2, String>}
      %push_pre(String.split(cs, sep), cur, c) : {List.reverse.go(&2, String, pre(String.reverse(cur), String.split.push(c, String.split(cs, sep))), acc) == List.reverse.go(&2, String, _, acc) : List<&2, String>}
      {==}

law tc_gen:
  for s: String
  for +acc: List<&2, String>
  for +cur: String
  for +sep: Char
  {List.reverse.go(&2, String, pre(String.reverse(cur), String.split(s, sep)), acc) == String.tcsplit.go(s, acc, cur, sep) : List<&2, String>}

def tc_gen(s, acc, cur, sep):
  match s:
    case SNil{}:
      %String_append.id_r(String.reverse(cur)) : {_ <> acc == String.reverse(cur) <> acc : List<&2, String>}
      {==}
    case SCon{+c, +cs}:
      split_step(Char.is_eq(c, sep), cs, acc, cur, c, sep, tc_gen(cs, String.reverse(cur) <> acc, "", sep), tc_gen(cs, acc, SCon{c, cur}, sep))

def splitEqTcsplit(s0, sep):
  +s = s0
  %tc_gen(s, [], "", sep) : {String.split(s, sep) == List.reverse.go(&2, String, _, []) : List<&2, String>}
  %pre_split(s, sep) : {String.split(s, sep) == List.reverse.go(&2, String, List.reverse.go(&2, String, _, []), []) : List<&2, String>}
  rev_rev(String.split(s, sep), [])

law app_assoc:
  for +a: String
  for +b: String
  for +c: String
  {String.append(a, String.append(b, c)) == String.append(String.append(a, b), c) : String}

def app_assoc(a, b, c):
  match a:
    case SNil{}:
      {==}
    case SCon{x, t}:
      %app_assoc(t, b, c) : {SCon{x, String.append(t, String.append(b, c))} == SCon{x, _} : String}
      {==}

law join_gen:
  for +t: List<&2, String>
  for +h: String
  for +ys: List<&2, String>
  for +acc: String
  for +sep: String
  for +first: Bool
  {String.tcjoin.go(List.reverse.go(&2, String, t, h <> ys), acc, sep, first) == String.tcjoin.go(ys, String.append(String.join.go(t, h, sep), L.If(String, first, _ => acc, _ => String.append(sep, acc))), sep, False{}) : String}

def join_gen(t, h, ys, acc, sep, first):
  match t:
    case Nil{}:
      {==}
    case Con{+h2, +t2}:
      %app_assoc(h, String.append(sep, String.join.go(t2, h2, sep)), L.If(String, first, _ => acc, _ => String.append(sep, acc))) : {String.tcjoin.go(List.reverse.go(&2, String, t2, h2 <> h <> ys), acc, sep, first) == String.tcjoin.go(ys, _, sep, False{}) : String}
      %app_assoc(sep, String.join.go(t2, h2, sep), L.If(String, first, _ => acc, _ => String.append(sep, acc))) : {String.tcjoin.go(List.reverse.go(&2, String, t2, h2 <> h <> ys), acc, sep, first) == String.tcjoin.go(ys, String.append(h, _), sep, False{}) : String}
      join_gen(t2, h2, h <> ys, acc, sep, first)

def joinEqTcJoin(xs, sep0):
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +sep = sep0
      %Equal.sym(String, String.tcjoin.go(List.reverse.go(&2, String, t, [h]), "", sep, True{}), String.append(String.join.go(t, h, sep), ""), join_gen(t, h, [], "", sep, True{})) : {String.join.go(t, h, sep) == _ : String}
      String_append.id_r(String.join.go(t, h, sep))

law headTailOk:
  for x: String
  for e: {Nat.is_ge(String.length(x), 1n) == True{} : Bool}
  for -char: Char
  {x == SCon{String.head(x, char), String.tail(x)} : String}

def headTailOk(x, e, char):
  match x:
    case SNil{}:
      Empty.absurd({"" == SCon{char, ""} : String}, (%e : Bool.disc_True(_); Unit{}))
    case SCon{head, tail}:
      {==}

def replaceSameEqId.lemma(
  char: Char,
  head: Char,
  -tail: String,
  x1: Bool,
  +x: {x1 == Char.is_eq(head, char) : Bool}
) -> {SCon{head, tail} == SCon{Bool.pick(
  Char,
  Char.is_eq(head, char),
  char,
  head
), tail} : String}:
  match x1:
    case True{}:
      %x : {SCon{head, tail} == SCon{Bool.pick(Char, _, char, head), tail} : String}
      %Char.is_eq.eq(head,char,x) : {SCon{head, tail} == SCon{_, tail} : String}
      {==}
    case False{}:
      %x : {SCon{head, tail} == SCon{Bool.pick(Char, _, char, head), tail} : String}
      {==}

law replaceSameEqId:
  for x: String
  for +char: Char
  {x == String.replace(char, char, x) : String}

def replaceSameEqId(x, char):
  match x:
    case SNil{}:
      {==}
    case SCon{+head, tail}:
      %replaceSameEqId(tail, char) : {SCon{head, tail} == SCon{Bool.pick(Char, Char.is_eq(head, char), char, head), _} : String}
      replaceSameEqId.lemma(
        char,
        head,
        tail,
        Char.is_eq(head, char),
        {==}
      )

law tctakeEqTake:
  for s: String
  for n: Nat
  {String.take(s,n)==String.tctake(s,n):String}

def tctake.lemma(
  s: String,
  n: Nat,
  acc: String
) -> {String.reverse.go(acc, String.take(s, n)) == String.tctake.go(s, n, acc) : String}:
  match s n:
    case SNil{} 0n:
      {==}
    case SNil{} 1n+p:
      {==}
    case SCon{c, cs} 0n:
      {==}
    case SCon{c, cs} 1n+p:
      tctake.lemma(cs, p, SCon{c, acc})

def tctakeEqTake(s,n):
  match s n:
    case SNil{} 0n:
      {==}
    case SNil{} 1n+p:
      {==}
    case SCon{c, cs} 0n:
      {==}
    case SCon{c, cs} 1n+p:
      tctake.lemma(cs, p, SCon{c, ""})