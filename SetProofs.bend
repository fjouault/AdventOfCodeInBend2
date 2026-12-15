import Base
import ./SetLaws.bend as SetLaws
import ./Set.bend as Set
import ./List.bend as List
import ./CharProofs.bend as C

# --- string comparison ---------------------------------------------------------

def cmpo(r: (String & String) & Cmp) -> Cmp:
  ((a, b), c) = r
  c

def rec_c(hx: Char, hy: Char, r: (String & String) & Cmp) -> {cmpo(String.cmp.rec(hx, hy, r)) == cmpo(r) : Cmp}:
  ((a, b), c) = r
  {==}

def fin_t(+t1: String, +t2: String, hc: (Char & Char) & Cmp, e: {True{} == Cmp.is_eq(cmpo(String.cmp.fin(t1, t2, hc))) : Bool}) -> {True{} == Cmp.is_eq(cmpo(String.cmp(t1, t2))) : Bool}:
  ((hx, hy), c) = hc
  match c:
    case LT{}:
      C.tf_absurd({True{} == Cmp.is_eq(cmpo(String.cmp(t1, t2))) : Bool}, e)
    case EQ{}:
      %rec_c(hx, hy, String.cmp(t1, t2)) : {True{} == Cmp.is_eq(_) : Bool}
      e
    case GT{}:
      C.tf_absurd({True{} == Cmp.is_eq(cmpo(String.cmp(t1, t2))) : Bool}, e)

def ceq(a: String, b: String) -> Bool:
  Cmp.is_eq(cmpo(String.cmp(a, b)))

def fin_c(t1: String, t2: String, hx: Char, hy: Char, c: Cmp, e: {True{} == Cmp.is_eq(cmpo(String.cmp.fin(t1, t2, ((hx, hy), c)))) : Bool}) -> {True{} == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}:
      e
    case EQ{}:
      {==}
    case GT{}:
      e

def ceq_con(
  h1: Char, h2: Char, +t1: String, +t2: String,
  e: {True{} == Cmp.is_eq(cmpo(String.cmp.fin(t1, t2, Char.cmp(h1, h2)))) : Bool},
  tt: {t1 == t2 : String}
) -> {SCon{h1, t1} == SCon{h2, t2} : String}:
  match h1 h2:
    case Chr{+x} Chr{+y}:
      %C.U32.is_eq.eq(x, y, fin_c(t1, t2, Chr{x}, Chr{y}, U32.cmp(x, y), e)) : {SCon{Chr{x}, t1} == SCon{Chr{_}, t2} : String}
      %tt : {SCon{Chr{x}, t1} == SCon{Chr{x}, _} : String}
      {==}

def ceq_eq(a: String, b: String, e: {True{} == ceq(a, b) : Bool}) -> {a == b : String}:
  match a b:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{h, t}:
      C.tf_absurd({SNil{} == SCon{h, t} : String}, e)
    case SCon{h, t} SNil{}:
      C.tf_absurd({SCon{h, t} == SNil{} : String}, e)
    case SCon{+h1, +t1} SCon{+h2, +t2}:
      +e2 = e
      ceq_con(h1, h2, t1, t2, e2, ceq_eq(t1, t2, fin_t(t1, t2, Char.cmp(h1, h2), e2)))

# --- the bit a key reads at a position ---------------------------------------

def bgo(key: String, ci: Nat, off: Nat) -> Bool:
  match key:
    case SNil{}:
      False{}
    case SCon{c, t}:
      match ci:
        case 0n:
          Pair.snd(Char, Bool, Map.bit.chr(c, off))
        case 1n+j:
          bgo(t, j, off)

def chr_eta(c: Char, t: String, off: Nat) -> {Map.bit.go.chr(t, Map.bit.chr(c, off)) == (SCon{c, t}, Pair.snd(Char, Bool, Map.bit.chr(c, off))) : String & Bool}:
  match c off:
    case Chr{+x} 0n:
      {==}
    case Chr{+x} 1n+b:
      {==}

def bgo_eta(key: String, ci: Nat, off: Nat) -> {Map.bit.go(key, ci, off) == (key, bgo(key, ci, off)) : String & Bool}:
  match key:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      match ci:
        case 0n:
          chr_eta(c, t, off)
        case 1n+j:
          %Equal.sym(String & Bool, Map.bit.go(t, j, off), (t, bgo(t, j, off)), bgo_eta(t, j, off)) : {Map.bit.go.rec(c, _) == (SCon{c, t}, bgo(t, j, off)) : String & Bool}
          {==}

def bat(key: String, co: Nat & Nat) -> Bool:
  (ci, off) = co
  bgo(key, ci, off)

def bat_eta(key: String, co: Nat & Nat) -> {Map.bit.at(key, co) == (key, bat(key, co)) : String & Bool}:
  (ci, off) = co
  bgo_eta(key, ci, off)

def bitB(key: String, pos: Nat) -> Bool:
  bat(key, Nat.divmod(pos, 33n))

def bit_eta(key: String, pos: Nat) -> {Map.bit(key, pos) == (key, bitB(key, pos)) : String & Bool}:
  bat_eta(key, Nat.divmod(pos, 33n))

def bit_ate(key: String, pos: Nat) -> {(key, bitB(key, pos)) == Map.bit(key, pos) : String & Bool}:
  Equal.sym(String & Bool, Map.bit(key, pos), (key, bitB(key, pos)), bit_eta(key, pos))

# --- lookup, without the rebuilding ------------------------------------------


def look(m: Map<&2, Unit>, +key: String) -> Maybe<&2, String>:
  match m:
    case MTip{}:
      None{}
    case MLeaf{k, v}:
      Some{k}
    case MNode{p, lo, hi}:
      Bool.pick(Maybe<&2, String>, bitB(key, p), look(hi, key), look(lo, key))

def mf(f: Maybe<&2, String>, key: String) -> Bool:
  match f:
    case None{}:
      False{}
    case Some{k}:
      ceq(key, k)

def hsnd(m: Map<&2, Unit>, key: String) -> Bool:
  Pair.snd(Map<&2, Unit>, Bool, Map.has(&2, Unit, m, key))

def hl_leaf(v: Unit, r: (String & String) & Cmp) -> {Pair.snd(Map<&2, Unit>, Bool, Map.has.leaf(&2, Unit, v, r)) == Cmp.is_eq(cmpo(r)) : Bool}:
  ((a, b), c) = r
  {==}

def lo_snd(p: Nat, hi: Map<&2, Unit>, r0: Map<&2, Unit> & Bool) -> {Pair.snd(Map<&2, Unit>, Bool, Map.lo(&2, Unit, Bool, p, hi, r0)) == Pair.snd(Map<&2, Unit>, Bool, r0) : Bool}:
  (a, b) = r0
  {==}

def hi_snd(p: Nat, lo: Map<&2, Unit>, r0: Map<&2, Unit> & Bool) -> {Pair.snd(Map<&2, Unit>, Bool, Map.hi(&2, Unit, Bool, p, lo, r0)) == Pair.snd(Map<&2, Unit>, Bool, r0) : Bool}:
  (a, b) = r0
  {==}

def hg_lo(p: Nat, lo: Map<&2, Unit>, hi: Map<&2, Unit>, key: String) -> {Pair.snd(Map<&2, Unit>, Bool, Map.has.go(&2, Unit, MNode{p, lo, hi}, (key, False{}))) == hsnd(lo, key) : Bool}:
  match lo hi:
    case MTip{} MTip{}:
      {==}
    case MTip{} MLeaf{k2, v2}:
      {==}
    case MTip{} MNode{q2, c2, d2}:
      {==}
    case MLeaf{k, v} MTip{}:
      lo_snd(p, MTip{}, Map.has.leaf(&2, Unit, v, String.cmp(key, k)))
    case MLeaf{k, v} MLeaf{k2, v2}:
      lo_snd(p, MLeaf{k2, v2}, Map.has.leaf(&2, Unit, v, String.cmp(key, k)))
    case MLeaf{k, v} MNode{q2, c2, d2}:
      lo_snd(p, MNode{q2, c2, d2}, Map.has.leaf(&2, Unit, v, String.cmp(key, k)))
    case MNode{+q, c, d} MTip{}:
      lo_snd(p, MTip{}, Map.has.go(&2, Unit, MNode{q, c, d}, Map.bit(key, q)))
    case MNode{+q, c, d} MLeaf{k2, v2}:
      lo_snd(p, MLeaf{k2, v2}, Map.has.go(&2, Unit, MNode{q, c, d}, Map.bit(key, q)))
    case MNode{+q, c, d} MNode{q2, c2, d2}:
      lo_snd(p, MNode{q2, c2, d2}, Map.has.go(&2, Unit, MNode{q, c, d}, Map.bit(key, q)))

def hg_hi(p: Nat, lo: Map<&2, Unit>, hi: Map<&2, Unit>, key: String) -> {Pair.snd(Map<&2, Unit>, Bool, Map.has.go(&2, Unit, MNode{p, lo, hi}, (key, True{}))) == hsnd(hi, key) : Bool}:
  match lo hi:
    case MTip{} MTip{}:
      {==}
    case MLeaf{k2, v2} MTip{}:
      {==}
    case MNode{q2, c2, d2} MTip{}:
      {==}
    case MTip{} MLeaf{k, v}:
      hi_snd(p, MTip{}, Map.has.leaf(&2, Unit, v, String.cmp(key, k)))
    case MLeaf{k2, v2} MLeaf{k, v}:
      hi_snd(p, MLeaf{k2, v2}, Map.has.leaf(&2, Unit, v, String.cmp(key, k)))
    case MNode{q2, c2, d2} MLeaf{k, v}:
      hi_snd(p, MNode{q2, c2, d2}, Map.has.leaf(&2, Unit, v, String.cmp(key, k)))
    case MTip{} MNode{+q, c, d}:
      hi_snd(p, MTip{}, Map.has.go(&2, Unit, MNode{q, c, d}, Map.bit(key, q)))
    case MLeaf{k2, v2} MNode{+q, c, d}:
      hi_snd(p, MLeaf{k2, v2}, Map.has.go(&2, Unit, MNode{q, c, d}, Map.bit(key, q)))
    case MNode{q2, c2, d2} MNode{+q, c, d}:
      hi_snd(p, MNode{q2, c2, d2}, Map.has.go(&2, Unit, MNode{q, c, d}, Map.bit(key, q)))

def hnode(
  +p: Nat, +lo: Map<&2, Unit>, +hi: Map<&2, Unit>, +key: String, b: Bool,
  ihlo: {hsnd(lo, key) == mf(look(lo, key), key) : Bool},
  ihhi: {hsnd(hi, key) == mf(look(hi, key), key) : Bool}
) -> {Pair.snd(Map<&2, Unit>, Bool, Map.has.go(&2, Unit, MNode{p, lo, hi}, (key, b))) == mf(Bool.pick(Maybe<&2, String>, b, look(hi, key), look(lo, key)), key) : Bool}:
  match b:
    case False{}:
      Equal.trans(Bool, Pair.snd(Map<&2, Unit>, Bool, Map.has.go(&2, Unit, MNode{p, lo, hi}, (key, False{}))), hsnd(lo, key), mf(look(lo, key), key), hg_lo(p, lo, hi, key), ihlo)
    case True{}:
      Equal.trans(Bool, Pair.snd(Map<&2, Unit>, Bool, Map.has.go(&2, Unit, MNode{p, lo, hi}, (key, True{}))), hsnd(hi, key), mf(look(hi, key), key), hg_hi(p, lo, hi, key), ihhi)

def has_look(m: Map<&2, Unit>, +key: String) -> {hsnd(m, key) == mf(look(m, key), key) : Bool}:
  match m:
    case MTip{}:
      {==}
    case MLeaf{k, v}:
      hl_leaf(v, String.cmp(key, k))
    case MNode{+p, +lo, +hi}:
      %bit_ate(key, p) : {Pair.snd(Map<&2, Unit>, Bool, Map.has.go(&2, Unit, MNode{p, lo, hi}, _)) == mf(Bool.pick(Maybe<&2, String>, bitB(key, p), look(hi, key), look(lo, key)), key) : Bool}
      hnode(p, lo, hi, key, bitB(key, p), has_look(lo, key), has_look(hi, key))

def lo_seek(
  p: Nat, -H: Map<&2, Unit>, -X: Map<&2, Unit>, -key: String, -f: Maybe<&2, String>,
  -r: Map<&2, Unit> & String & Maybe<&2, String>,
  e: {r == (X, (key, f)) : Map<&2, Unit> & String & Maybe<&2, String>}
) -> {Map.lo(&2, Unit, String & Maybe<&2, String>, p, H, r) == (MNode{p, X, H}, (key, f)) : Map<&2, Unit> & String & Maybe<&2, String>}:
  Equal.cong(Map<&2, Unit> & String & Maybe<&2, String>, Map<&2, Unit> & String & Maybe<&2, String>, z => Map.lo(&2, Unit, String & Maybe<&2, String>, p, H, z), r, (X, (key, f)), e)

def hi_seek(
  p: Nat, -L: Map<&2, Unit>, -X: Map<&2, Unit>, -key: String, -f: Maybe<&2, String>,
  -r: Map<&2, Unit> & String & Maybe<&2, String>,
  e: {r == (X, (key, f)) : Map<&2, Unit> & String & Maybe<&2, String>}
) -> {Map.hi(&2, Unit, String & Maybe<&2, String>, p, L, r) == (MNode{p, L, X}, (key, f)) : Map<&2, Unit> & String & Maybe<&2, String>}:
  Equal.cong(Map<&2, Unit> & String & Maybe<&2, String>, Map<&2, Unit> & String & Maybe<&2, String>, z => Map.hi(&2, Unit, String & Maybe<&2, String>, p, L, z), r, (X, (key, f)), e)

def sk_node(
  b: Bool, +p: Nat, lo: Map<&2, Unit>, hi: Map<&2, Unit>, +key: String,
  ihlo: {Map.seek(&2, Unit, lo, key) == (lo, (key, look(lo, key))) : Map<&2, Unit> & String & Maybe<&2, String>},
  ihhi: {Map.seek(&2, Unit, hi, key) == (hi, (key, look(hi, key))) : Map<&2, Unit> & String & Maybe<&2, String>}
) -> {Map.seek.go(&2, Unit, MNode{p, lo, hi}, (key, b)) == (MNode{p, lo, hi}, (key, Bool.pick(Maybe<&2, String>, b, look(hi, key), look(lo, key)))) : Map<&2, Unit> & String & Maybe<&2, String>}:
  match b lo hi:
    case False{} MTip{} MTip{}:
      {==}
    case False{} MTip{} MLeaf{k2, v2}:
      {==}
    case False{} MTip{} MNode{q2, c2, d2}:
      {==}
    case False{} MLeaf{k, v} MTip{}:
      {==}
    case False{} MLeaf{k, v} MLeaf{k2, v2}:
      {==}
    case False{} MLeaf{k, v} MNode{q2, c2, d2}:
      {==}
    case False{} MNode{+q, +c, +d} MTip{}:
      lo_seek(p, MTip{}, MNode{q, c, d}, key, look(MNode{q, c, d}, key), Map.seek(&2, Unit, MNode{q, c, d}, key), ihlo)
    case False{} MNode{+q, +c, +d} MLeaf{k2, v2}:
      lo_seek(p, MLeaf{k2, v2}, MNode{q, c, d}, key, look(MNode{q, c, d}, key), Map.seek(&2, Unit, MNode{q, c, d}, key), ihlo)
    case False{} MNode{+q, +c, +d} MNode{q2, c2, d2}:
      lo_seek(p, MNode{q2, c2, d2}, MNode{q, c, d}, key, look(MNode{q, c, d}, key), Map.seek(&2, Unit, MNode{q, c, d}, key), ihlo)
    case True{} MTip{} MTip{}:
      {==}
    case True{} MLeaf{k2, v2} MTip{}:
      {==}
    case True{} MNode{q2, c2, d2} MTip{}:
      {==}
    case True{} MTip{} MLeaf{k, v}:
      {==}
    case True{} MLeaf{k2, v2} MLeaf{k, v}:
      {==}
    case True{} MNode{q2, c2, d2} MLeaf{k, v}:
      {==}
    case True{} MTip{} MNode{+q, +c, +d}:
      hi_seek(p, MTip{}, MNode{q, c, d}, key, look(MNode{q, c, d}, key), Map.seek(&2, Unit, MNode{q, c, d}, key), ihhi)
    case True{} MLeaf{k2, v2} MNode{+q, +c, +d}:
      hi_seek(p, MLeaf{k2, v2}, MNode{q, c, d}, key, look(MNode{q, c, d}, key), Map.seek(&2, Unit, MNode{q, c, d}, key), ihhi)
    case True{} MNode{q2, c2, d2} MNode{+q, +c, +d}:
      hi_seek(p, MNode{q2, c2, d2}, MNode{q, c, d}, key, look(MNode{q, c, d}, key), Map.seek(&2, Unit, MNode{q, c, d}, key), ihhi)

def seek_eta(m: Map<&2, Unit>, +key: String) -> {Map.seek(&2, Unit, m, key) == (m, (key, look(m, key))) : Map<&2, Unit> & String & Maybe<&2, String>}:
  match m:
    case MTip{}:
      {==}
    case MLeaf{k, v}:
      {==}
    case MNode{+p, +lo, +hi}:
      %bit_ate(key, p) : {Map.seek.go(&2, Unit, MNode{p, lo, hi}, _) == (MNode{p, lo, hi}, (key, look(MNode{p, lo, hi}, key))) : Map<&2, Unit> & String & Maybe<&2, String>}
      sk_node(bitB(key, p), p, lo, hi, key, seek_eta(lo, key), seek_eta(hi, key))

# --- what an insertion changes: each lookup is the old one, or the new key ----

def E(r: Maybe<&2, String>, m: Maybe<&2, String>, key: String) -> Data:
  Either<&2, &2, {r == m : Maybe<&2, String>}, {r == Some{key} : Maybe<&2, String>}>

def pick_either(
  by: Bool, -A1: Maybe<&2, String>, -A2: Maybe<&2, String>, -B1: Maybe<&2, String>, -B2: Maybe<&2, String>, -key: String,
  ea: E(A1, A2, key), eb: E(B1, B2, key)
) -> E(Bool.pick(Maybe<&2, String>, by, A1, B1), Bool.pick(Maybe<&2, String>, by, A2, B2), key):
  match by:
    case True{}:
      ea
    case False{}:
      eb

def pt_node(
  b: Bool, +p: Nat, lo: Map<&2, Unit>, hi: Map<&2, Unit>, +key: String, x: Unit, +y: String,
  ihlo: E(look(Map.put(&2, Unit, lo, key, x), y), look(lo, y), key),
  ihhi: E(look(Map.put(&2, Unit, hi, key, x), y), look(hi, y), key)
) -> E(look(Map.put.go(&2, Unit, MNode{p, lo, hi}, x, (key, b)), y), look(MNode{p, lo, hi}, y), key):
  match b lo hi:
    case False{} MTip{} MTip{}:
      pick_either(bitB(y, p), look(MTip{}, y), look(MTip{}, y), Some{key}, None{}, key, Inl{{==}}, Inr{{==}})
    case False{} MTip{} MLeaf{+k2, v2}:
      pick_either(bitB(y, p), look(MLeaf{k2, v2}, y), look(MLeaf{k2, v2}, y), Some{key}, None{}, key, Inl{{==}}, Inr{{==}})
    case False{} MTip{} MNode{+q2, +c2, +d2}:
      pick_either(bitB(y, p), look(MNode{q2, c2, d2}, y), look(MNode{q2, c2, d2}, y), Some{key}, None{}, key, Inl{{==}}, Inr{{==}})
    case False{} MLeaf{k, v} MTip{}:
      Inl{{==}}
    case False{} MLeaf{k, v} MLeaf{k2, v2}:
      Inl{{==}}
    case False{} MLeaf{k, v} MNode{q2, c2, d2}:
      Inl{{==}}
    case False{} MNode{+q, +c, +d} MTip{}:
      pick_either(bitB(y, p), look(MTip{}, y), look(MTip{}, y), look(Map.put(&2, Unit, MNode{q, c, d}, key, x), y), look(MNode{q, c, d}, y), key, Inl{{==}}, ihlo)
    case False{} MNode{+q, +c, +d} MLeaf{+k2, v2}:
      pick_either(bitB(y, p), look(MLeaf{k2, v2}, y), look(MLeaf{k2, v2}, y), look(Map.put(&2, Unit, MNode{q, c, d}, key, x), y), look(MNode{q, c, d}, y), key, Inl{{==}}, ihlo)
    case False{} MNode{+q, +c, +d} MNode{+q2, +c2, +d2}:
      pick_either(bitB(y, p), look(MNode{q2, c2, d2}, y), look(MNode{q2, c2, d2}, y), look(Map.put(&2, Unit, MNode{q, c, d}, key, x), y), look(MNode{q, c, d}, y), key, Inl{{==}}, ihlo)
    case True{} MTip{} MTip{}:
      pick_either(bitB(y, p), Some{key}, None{}, look(MTip{}, y), look(MTip{}, y), key, Inr{{==}}, Inl{{==}})
    case True{} MLeaf{+k2, v2} MTip{}:
      pick_either(bitB(y, p), Some{key}, None{}, look(MLeaf{k2, v2}, y), look(MLeaf{k2, v2}, y), key, Inr{{==}}, Inl{{==}})
    case True{} MNode{+q2, +c2, +d2} MTip{}:
      pick_either(bitB(y, p), Some{key}, None{}, look(MNode{q2, c2, d2}, y), look(MNode{q2, c2, d2}, y), key, Inr{{==}}, Inl{{==}})
    case True{} MTip{} MLeaf{k, v}:
      Inl{{==}}
    case True{} MLeaf{k2, v2} MLeaf{k, v}:
      Inl{{==}}
    case True{} MNode{q2, c2, d2} MLeaf{k, v}:
      Inl{{==}}
    case True{} MTip{} MNode{+q, +c, +d}:
      pick_either(bitB(y, p), look(Map.put(&2, Unit, MNode{q, c, d}, key, x), y), look(MNode{q, c, d}, y), look(MTip{}, y), look(MTip{}, y), key, ihhi, Inl{{==}})
    case True{} MLeaf{+k2, v2} MNode{+q, +c, +d}:
      pick_either(bitB(y, p), look(Map.put(&2, Unit, MNode{q, c, d}, key, x), y), look(MNode{q, c, d}, y), look(MLeaf{k2, v2}, y), look(MLeaf{k2, v2}, y), key, ihhi, Inl{{==}})
    case True{} MNode{+q2, +c2, +d2} MNode{+q, +c, +d}:
      pick_either(bitB(y, p), look(Map.put(&2, Unit, MNode{q, c, d}, key, x), y), look(MNode{q, c, d}, y), look(MNode{q2, c2, d2}, y), look(MNode{q2, c2, d2}, y), key, ihhi, Inl{{==}})

def put_look(m: Map<&2, Unit>, +key: String, +x: Unit, +y: String) -> E(look(Map.put(&2, Unit, m, key, x), y), look(m, y), key):
  match m:
    case MTip{}:
      Inr{{==}}
    case MLeaf{k, v}:
      Inl{{==}}
    case MNode{+p, +lo, +hi}:
      %bit_ate(key, p) : E(look(Map.put.go(&2, Unit, MNode{p, lo, hi}, x, _), y), look(MNode{p, lo, hi}, y), key)
      pt_node(bitB(key, p), p, lo, hi, key, x, y, put_look(lo, key, x, y), put_look(hi, key, x, y))

def pe_lo(by: Bool, -A: Maybe<&2, String>, -key: String) -> E(Bool.pick(Maybe<&2, String>, by, A, Some{key}), A, key):
  match by:
    case True{}:
      Inl{{==}}
    case False{}:
      Inr{{==}}

def pe_hi(by: Bool, -A: Maybe<&2, String>, -key: String) -> E(Bool.pick(Maybe<&2, String>, by, Some{key}, A), A, key):
  match by:
    case True{}:
      Inr{{==}}
    case False{}:
      Inl{{==}}

def spl_b(b: Bool, +p: Nat, -key: String, x: Unit, +rest: Map<&2, Unit>, +y: String) -> E(look(Map.ins.splice.bit(&2, Unit, x, rest, p, (key, b)), y), look(rest, y), key):
  match b:
    case False{}:
      pe_lo(bitB(y, p), look(rest, y), key)
    case True{}:
      pe_hi(bitB(y, p), look(rest, y), key)

def splice_look(+p: Nat, +key: String, x: Unit, +rest: Map<&2, Unit>, +y: String) -> E(look(Map.ins.splice(&2, Unit, p, key, x, rest), y), look(rest, y), key):
  %bit_ate(key, p) : E(look(Map.ins.splice.bit(&2, Unit, x, rest, p, _), y), look(rest, y), key)
  spl_b(bitB(key, p), p, key, x, rest, y)

def in_node(
  t: Bool, b: Bool, +pos: Nat, lo: Map<&2, Unit>, hi: Map<&2, Unit>, +key: String, +x: Unit, +p: Nat, +y: String,
  ihlo: E(look(Map.ins(&2, Unit, lo, key, x, p), y), look(lo, y), key),
  ihhi: E(look(Map.ins(&2, Unit, hi, key, x, p), y), look(hi, y), key)
) -> E(look(Map.ins.go(&2, Unit, MNode{pos, lo, hi}, x, p, (key, b), t), y), look(MNode{pos, lo, hi}, y), key):
  match t b lo hi:
    case False{} False{} MTip{} MTip{}:
      splice_look(p, key, x, MNode{pos, MTip{}, MTip{}}, y)
    case False{} False{} MTip{} MLeaf{+k2, +v2}:
      splice_look(p, key, x, MNode{pos, MTip{}, MLeaf{k2, v2}}, y)
    case False{} False{} MTip{} MNode{+q2, +c2, +d2}:
      splice_look(p, key, x, MNode{pos, MTip{}, MNode{q2, c2, d2}}, y)
    case False{} False{} MLeaf{+k, +v} MTip{}:
      splice_look(p, key, x, MNode{pos, MLeaf{k, v}, MTip{}}, y)
    case False{} False{} MLeaf{+k, +v} MLeaf{+k2, +v2}:
      splice_look(p, key, x, MNode{pos, MLeaf{k, v}, MLeaf{k2, v2}}, y)
    case False{} False{} MLeaf{+k, +v} MNode{+q2, +c2, +d2}:
      splice_look(p, key, x, MNode{pos, MLeaf{k, v}, MNode{q2, c2, d2}}, y)
    case False{} False{} MNode{+q, +c, +d} MTip{}:
      splice_look(p, key, x, MNode{pos, MNode{q, c, d}, MTip{}}, y)
    case False{} False{} MNode{+q, +c, +d} MLeaf{+k2, +v2}:
      splice_look(p, key, x, MNode{pos, MNode{q, c, d}, MLeaf{k2, v2}}, y)
    case False{} False{} MNode{+q, +c, +d} MNode{+q2, +c2, +d2}:
      splice_look(p, key, x, MNode{pos, MNode{q, c, d}, MNode{q2, c2, d2}}, y)
    case False{} True{} MTip{} MTip{}:
      splice_look(p, key, x, MNode{pos, MTip{}, MTip{}}, y)
    case False{} True{} MTip{} MLeaf{+k2, +v2}:
      splice_look(p, key, x, MNode{pos, MTip{}, MLeaf{k2, v2}}, y)
    case False{} True{} MTip{} MNode{+q2, +c2, +d2}:
      splice_look(p, key, x, MNode{pos, MTip{}, MNode{q2, c2, d2}}, y)
    case False{} True{} MLeaf{+k, +v} MTip{}:
      splice_look(p, key, x, MNode{pos, MLeaf{k, v}, MTip{}}, y)
    case False{} True{} MLeaf{+k, +v} MLeaf{+k2, +v2}:
      splice_look(p, key, x, MNode{pos, MLeaf{k, v}, MLeaf{k2, v2}}, y)
    case False{} True{} MLeaf{+k, +v} MNode{+q2, +c2, +d2}:
      splice_look(p, key, x, MNode{pos, MLeaf{k, v}, MNode{q2, c2, d2}}, y)
    case False{} True{} MNode{+q, +c, +d} MTip{}:
      splice_look(p, key, x, MNode{pos, MNode{q, c, d}, MTip{}}, y)
    case False{} True{} MNode{+q, +c, +d} MLeaf{+k2, +v2}:
      splice_look(p, key, x, MNode{pos, MNode{q, c, d}, MLeaf{k2, v2}}, y)
    case False{} True{} MNode{+q, +c, +d} MNode{+q2, +c2, +d2}:
      splice_look(p, key, x, MNode{pos, MNode{q, c, d}, MNode{q2, c2, d2}}, y)
    case True{} False{} MTip{} MTip{}:
      pick_either(bitB(y, pos), look(MTip{}, y), look(MTip{}, y), Some{key}, None{}, key, Inl{{==}}, Inr{{==}})
    case True{} False{} MTip{} MLeaf{+k2, +v2}:
      pick_either(bitB(y, pos), look(MLeaf{k2, v2}, y), look(MLeaf{k2, v2}, y), Some{key}, None{}, key, Inl{{==}}, Inr{{==}})
    case True{} False{} MTip{} MNode{+q2, +c2, +d2}:
      pick_either(bitB(y, pos), look(MNode{q2, c2, d2}, y), look(MNode{q2, c2, d2}, y), Some{key}, None{}, key, Inl{{==}}, Inr{{==}})
    case True{} False{} MLeaf{+k, +v} MTip{}:
      pick_either(bitB(y, pos), look(MTip{}, y), look(MTip{}, y), look(Map.ins.splice(&2, Unit, p, key, x, MLeaf{k, v}), y), look(MLeaf{k, v}, y), key, Inl{{==}}, splice_look(p, key, x, MLeaf{k, v}, y))
    case True{} False{} MLeaf{+k, +v} MLeaf{+k2, +v2}:
      pick_either(bitB(y, pos), look(MLeaf{k2, v2}, y), look(MLeaf{k2, v2}, y), look(Map.ins.splice(&2, Unit, p, key, x, MLeaf{k, v}), y), look(MLeaf{k, v}, y), key, Inl{{==}}, splice_look(p, key, x, MLeaf{k, v}, y))
    case True{} False{} MLeaf{+k, +v} MNode{+q2, +c2, +d2}:
      pick_either(bitB(y, pos), look(MNode{q2, c2, d2}, y), look(MNode{q2, c2, d2}, y), look(Map.ins.splice(&2, Unit, p, key, x, MLeaf{k, v}), y), look(MLeaf{k, v}, y), key, Inl{{==}}, splice_look(p, key, x, MLeaf{k, v}, y))
    case True{} False{} MNode{+q, +c, +d} MTip{}:
      pick_either(bitB(y, pos), look(MTip{}, y), look(MTip{}, y), look(Map.ins(&2, Unit, MNode{q, c, d}, key, x, p), y), look(MNode{q, c, d}, y), key, Inl{{==}}, ihlo)
    case True{} False{} MNode{+q, +c, +d} MLeaf{+k2, +v2}:
      pick_either(bitB(y, pos), look(MLeaf{k2, v2}, y), look(MLeaf{k2, v2}, y), look(Map.ins(&2, Unit, MNode{q, c, d}, key, x, p), y), look(MNode{q, c, d}, y), key, Inl{{==}}, ihlo)
    case True{} False{} MNode{+q, +c, +d} MNode{+q2, +c2, +d2}:
      pick_either(bitB(y, pos), look(MNode{q2, c2, d2}, y), look(MNode{q2, c2, d2}, y), look(Map.ins(&2, Unit, MNode{q, c, d}, key, x, p), y), look(MNode{q, c, d}, y), key, Inl{{==}}, ihlo)
    case True{} True{} MTip{} MTip{}:
      pick_either(bitB(y, pos), Some{key}, None{}, look(MTip{}, y), look(MTip{}, y), key, Inr{{==}}, Inl{{==}})
    case True{} True{} MLeaf{+k, +v} MTip{}:
      pick_either(bitB(y, pos), Some{key}, None{}, look(MLeaf{k, v}, y), look(MLeaf{k, v}, y), key, Inr{{==}}, Inl{{==}})
    case True{} True{} MNode{+q, +c, +d} MTip{}:
      pick_either(bitB(y, pos), Some{key}, None{}, look(MNode{q, c, d}, y), look(MNode{q, c, d}, y), key, Inr{{==}}, Inl{{==}})
    case True{} True{} MTip{} MLeaf{+k2, +v2}:
      pick_either(bitB(y, pos), look(Map.ins.splice(&2, Unit, p, key, x, MLeaf{k2, v2}), y), look(MLeaf{k2, v2}, y), look(MTip{}, y), look(MTip{}, y), key, splice_look(p, key, x, MLeaf{k2, v2}, y), Inl{{==}})
    case True{} True{} MLeaf{+k, +v} MLeaf{+k2, +v2}:
      pick_either(bitB(y, pos), look(Map.ins.splice(&2, Unit, p, key, x, MLeaf{k2, v2}), y), look(MLeaf{k2, v2}, y), look(MLeaf{k, v}, y), look(MLeaf{k, v}, y), key, splice_look(p, key, x, MLeaf{k2, v2}, y), Inl{{==}})
    case True{} True{} MNode{+q, +c, +d} MLeaf{+k2, +v2}:
      pick_either(bitB(y, pos), look(Map.ins.splice(&2, Unit, p, key, x, MLeaf{k2, v2}), y), look(MLeaf{k2, v2}, y), look(MNode{q, c, d}, y), look(MNode{q, c, d}, y), key, splice_look(p, key, x, MLeaf{k2, v2}, y), Inl{{==}})
    case True{} True{} MTip{} MNode{+q2, +c2, +d2}:
      pick_either(bitB(y, pos), look(Map.ins(&2, Unit, MNode{q2, c2, d2}, key, x, p), y), look(MNode{q2, c2, d2}, y), look(MTip{}, y), look(MTip{}, y), key, ihhi, Inl{{==}})
    case True{} True{} MLeaf{+k, +v} MNode{+q2, +c2, +d2}:
      pick_either(bitB(y, pos), look(Map.ins(&2, Unit, MNode{q2, c2, d2}, key, x, p), y), look(MNode{q2, c2, d2}, y), look(MLeaf{k, v}, y), look(MLeaf{k, v}, y), key, ihhi, Inl{{==}})
    case True{} True{} MNode{+q, +c, +d} MNode{+q2, +c2, +d2}:
      pick_either(bitB(y, pos), look(Map.ins(&2, Unit, MNode{q2, c2, d2}, key, x, p), y), look(MNode{q2, c2, d2}, y), look(MNode{q, c, d}, y), look(MNode{q, c, d}, y), key, ihhi, Inl{{==}})

def ins_look(m: Map<&2, Unit>, +key: String, +x: Unit, +p: Nat, +y: String) -> E(look(Map.ins(&2, Unit, m, key, x, p), y), look(m, y), key):
  match m:
    case MTip{}:
      Inr{{==}}
    case MLeaf{+k, +v}:
      splice_look(p, key, x, MLeaf{k, v}, y)
    case MNode{+pos, +lo, +hi}:
      %bit_ate(key, pos) : E(look(Map.ins.go(&2, Unit, MNode{pos, lo, hi}, x, p, _, Nat.is_lt(pos, p)), y), look(MNode{pos, lo, hi}, y), key)
      in_node(Nat.is_lt(pos, p), bitB(key, pos), pos, lo, hi, key, x, p, y, ins_look(lo, key, x, p, y), ins_look(hi, key, x, p, y))

def seek_ate(+m: Map<&2, Unit>, +key: String) -> {(m, (key, look(m, key))) == Map.seek(&2, Unit, m, key) : Map<&2, Unit> & String & Maybe<&2, String>}:
  Equal.sym(Map<&2, Unit> & String & Maybe<&2, String>, Map.seek(&2, Unit, m, key), (m, (key, look(m, key))), seek_eta(m, key))

def sf_look(r: (String & String) & Cmp, +m: Map<&2, Unit>, +key: String, +y: String) -> E(look(Map.set.fin.go(&2, Unit, m, key, Unit{}, r), y), look(m, y), key):
  ((a, b), c) = r
  match c:
    case EQ{}:
      put_look(m, key, Unit{}, y)
    case LT{}:
      ins_look(m, key, Unit{}, Map.diff(a, b), y)
    case GT{}:
      ins_look(m, key, Unit{}, Map.diff(a, b), y)

def sg_look(f: Maybe<&2, String>, +m: Map<&2, Unit>, +key: String, +y: String) -> E(look(Map.set.go(&2, Unit, Unit{}, (m, (key, f))), y), look(m, y), key):
  match f:
    case None{}:
      Inr{{==}}
    case Some{k}:
      sf_look(String.cmp(key, k), m, key, y)

def add_look(+m: Map<&2, Unit>, +key: String, +y: String) -> E(look(Set.add(m, key), y), look(m, y), key):
  %seek_ate(m, key) : E(look(Map.set.go(&2, Unit, Unit{}, _), y), look(m, y), key)
  sg_look(look(m, key), m, key, y)

# --- the added key is found --------------------------------------------------

def bool_cmp_refl(b: Bool) -> {Bool.cmp(b, b) == EQ{} : Cmp}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def wcmp_refl(n: Nat, w: Word(n)) -> {Word.cmp(n, w, w) == EQ{} : Cmp}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{+b, +t}:
          %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, wcmp_refl(p, t)) : {Word.cmp.fin(b, b, _) == EQ{} : Cmp}
          bool_cmp_refl(b)

def u32_cmp_refl(x: U32) -> {U32.cmp(x, x) == EQ{} : Cmp}:
  match x:
    case U32{+w}:
      wcmp_refl(32n, w)

def cr_con(h: Char, +t: String, ih: {True{} == ceq(t, t) : Bool}) -> {True{} == Cmp.is_eq(cmpo(String.cmp.fin(t, t, Char.cmp(h, h)))) : Bool}:
  match h:
    case Chr{+x}:
      %Equal.sym(Cmp, U32.cmp(x, x), EQ{}, u32_cmp_refl(x)) : {True{} == Cmp.is_eq(cmpo(String.cmp.fin(t, t, ((Chr{x}, Chr{x}), _)))) : Bool}
      %Equal.sym(Cmp, cmpo(String.cmp.rec(Chr{x}, Chr{x}, String.cmp(t, t))), cmpo(String.cmp(t, t)), rec_c(Chr{x}, Chr{x}, String.cmp(t, t))) : {True{} == Cmp.is_eq(_) : Bool}
      ih

def ceq_refl(a: String) -> {True{} == ceq(a, a) : Bool}:
  match a:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      cr_con(h, t, ceq_refl(t))

def pick_lo(by: Bool, -A: Maybe<&2, String>, -B: Maybe<&2, String>, -key: String, eb: {by == False{} : Bool}, e: {B == Some{key} : Maybe<&2, String>}) -> {Bool.pick(Maybe<&2, String>, by, A, B) == Some{key} : Maybe<&2, String>}:
  match by:
    case False{}:
      e
    case True{}:
      C.tf_absurd({A == Some{key} : Maybe<&2, String>}, eb)

def pick_hi(by: Bool, -A: Maybe<&2, String>, -B: Maybe<&2, String>, -key: String, eb: {by == True{} : Bool}, e: {A == Some{key} : Maybe<&2, String>}) -> {Bool.pick(Maybe<&2, String>, by, A, B) == Some{key} : Maybe<&2, String>}:
  match by:
    case True{}:
      e
    case False{}:
      C.tf_absurd({B == Some{key} : Maybe<&2, String>}, Equal.sym(Bool, False{}, True{}, eb))

def sk_b(b: Bool, +p: Nat, +key: String, x: Unit, +rest: Map<&2, Unit>, eb: {bitB(key, p) == b : Bool}) -> {look(Map.ins.splice.bit(&2, Unit, x, rest, p, (key, b)), key) == Some{key} : Maybe<&2, String>}:
  match b:
    case False{}:
      pick_lo(bitB(key, p), look(rest, key), Some{key}, key, eb, {==})
    case True{}:
      pick_hi(bitB(key, p), Some{key}, look(rest, key), key, eb, {==})

def splice_key(+p: Nat, +key: String, x: Unit, +rest: Map<&2, Unit>) -> {look(Map.ins.splice(&2, Unit, p, key, x, rest), key) == Some{key} : Maybe<&2, String>}:
  %bit_ate(key, p) : {look(Map.ins.splice.bit(&2, Unit, x, rest, p, _), key) == Some{key} : Maybe<&2, String>}
  sk_b(bitB(key, p), p, key, x, rest, {==})

def ik_node(
  t: Bool, b: Bool, +pos: Nat, lo: Map<&2, Unit>, hi: Map<&2, Unit>, +key: String, +x: Unit, +p: Nat,
  eb: {bitB(key, pos) == b : Bool},
  ihlo: {look(Map.ins(&2, Unit, lo, key, x, p), key) == Some{key} : Maybe<&2, String>},
  ihhi: {look(Map.ins(&2, Unit, hi, key, x, p), key) == Some{key} : Maybe<&2, String>}
) -> {look(Map.ins.go(&2, Unit, MNode{pos, lo, hi}, x, p, (key, b), t), key) == Some{key} : Maybe<&2, String>}:
  match t b lo hi:
    case False{} False{} MTip{} MTip{}:
      splice_key(p, key, x, MNode{pos, MTip{}, MTip{}})
    case False{} False{} MTip{} MLeaf{+k2, +v2}:
      splice_key(p, key, x, MNode{pos, MTip{}, MLeaf{k2, v2}})
    case False{} False{} MTip{} MNode{+q2, +c2, +d2}:
      splice_key(p, key, x, MNode{pos, MTip{}, MNode{q2, c2, d2}})
    case False{} False{} MLeaf{+k, +v} MTip{}:
      splice_key(p, key, x, MNode{pos, MLeaf{k, v}, MTip{}})
    case False{} False{} MLeaf{+k, +v} MLeaf{+k2, +v2}:
      splice_key(p, key, x, MNode{pos, MLeaf{k, v}, MLeaf{k2, v2}})
    case False{} False{} MLeaf{+k, +v} MNode{+q2, +c2, +d2}:
      splice_key(p, key, x, MNode{pos, MLeaf{k, v}, MNode{q2, c2, d2}})
    case False{} False{} MNode{+q, +c, +d} MTip{}:
      splice_key(p, key, x, MNode{pos, MNode{q, c, d}, MTip{}})
    case False{} False{} MNode{+q, +c, +d} MLeaf{+k2, +v2}:
      splice_key(p, key, x, MNode{pos, MNode{q, c, d}, MLeaf{k2, v2}})
    case False{} False{} MNode{+q, +c, +d} MNode{+q2, +c2, +d2}:
      splice_key(p, key, x, MNode{pos, MNode{q, c, d}, MNode{q2, c2, d2}})
    case False{} True{} MTip{} MTip{}:
      splice_key(p, key, x, MNode{pos, MTip{}, MTip{}})
    case False{} True{} MTip{} MLeaf{+k2, +v2}:
      splice_key(p, key, x, MNode{pos, MTip{}, MLeaf{k2, v2}})
    case False{} True{} MTip{} MNode{+q2, +c2, +d2}:
      splice_key(p, key, x, MNode{pos, MTip{}, MNode{q2, c2, d2}})
    case False{} True{} MLeaf{+k, +v} MTip{}:
      splice_key(p, key, x, MNode{pos, MLeaf{k, v}, MTip{}})
    case False{} True{} MLeaf{+k, +v} MLeaf{+k2, +v2}:
      splice_key(p, key, x, MNode{pos, MLeaf{k, v}, MLeaf{k2, v2}})
    case False{} True{} MLeaf{+k, +v} MNode{+q2, +c2, +d2}:
      splice_key(p, key, x, MNode{pos, MLeaf{k, v}, MNode{q2, c2, d2}})
    case False{} True{} MNode{+q, +c, +d} MTip{}:
      splice_key(p, key, x, MNode{pos, MNode{q, c, d}, MTip{}})
    case False{} True{} MNode{+q, +c, +d} MLeaf{+k2, +v2}:
      splice_key(p, key, x, MNode{pos, MNode{q, c, d}, MLeaf{k2, v2}})
    case False{} True{} MNode{+q, +c, +d} MNode{+q2, +c2, +d2}:
      splice_key(p, key, x, MNode{pos, MNode{q, c, d}, MNode{q2, c2, d2}})
    case True{} False{} MTip{} MTip{}:
      pick_lo(bitB(key, pos), look(MTip{}, key), Some{key}, key, eb, {==})
    case True{} False{} MTip{} MLeaf{+k2, +v2}:
      pick_lo(bitB(key, pos), look(MLeaf{k2, v2}, key), Some{key}, key, eb, {==})
    case True{} False{} MTip{} MNode{+q2, +c2, +d2}:
      pick_lo(bitB(key, pos), look(MNode{q2, c2, d2}, key), Some{key}, key, eb, {==})
    case True{} False{} MLeaf{+k, +v} MTip{}:
      pick_lo(bitB(key, pos), look(MTip{}, key), look(Map.ins.splice(&2, Unit, p, key, x, MLeaf{k, v}), key), key, eb, splice_key(p, key, x, MLeaf{k, v}))
    case True{} False{} MLeaf{+k, +v} MLeaf{+k2, +v2}:
      pick_lo(bitB(key, pos), look(MLeaf{k2, v2}, key), look(Map.ins.splice(&2, Unit, p, key, x, MLeaf{k, v}), key), key, eb, splice_key(p, key, x, MLeaf{k, v}))
    case True{} False{} MLeaf{+k, +v} MNode{+q2, +c2, +d2}:
      pick_lo(bitB(key, pos), look(MNode{q2, c2, d2}, key), look(Map.ins.splice(&2, Unit, p, key, x, MLeaf{k, v}), key), key, eb, splice_key(p, key, x, MLeaf{k, v}))
    case True{} False{} MNode{+q, +c, +d} MTip{}:
      pick_lo(bitB(key, pos), look(MTip{}, key), look(Map.ins(&2, Unit, MNode{q, c, d}, key, x, p), key), key, eb, ihlo)
    case True{} False{} MNode{+q, +c, +d} MLeaf{+k2, +v2}:
      pick_lo(bitB(key, pos), look(MLeaf{k2, v2}, key), look(Map.ins(&2, Unit, MNode{q, c, d}, key, x, p), key), key, eb, ihlo)
    case True{} False{} MNode{+q, +c, +d} MNode{+q2, +c2, +d2}:
      pick_lo(bitB(key, pos), look(MNode{q2, c2, d2}, key), look(Map.ins(&2, Unit, MNode{q, c, d}, key, x, p), key), key, eb, ihlo)
    case True{} True{} MTip{} MTip{}:
      pick_hi(bitB(key, pos), Some{key}, look(MTip{}, key), key, eb, {==})
    case True{} True{} MLeaf{+k, +v} MTip{}:
      pick_hi(bitB(key, pos), Some{key}, look(MLeaf{k, v}, key), key, eb, {==})
    case True{} True{} MNode{+q, +c, +d} MTip{}:
      pick_hi(bitB(key, pos), Some{key}, look(MNode{q, c, d}, key), key, eb, {==})
    case True{} True{} MTip{} MLeaf{+k2, +v2}:
      pick_hi(bitB(key, pos), look(Map.ins.splice(&2, Unit, p, key, x, MLeaf{k2, v2}), key), look(MTip{}, key), key, eb, splice_key(p, key, x, MLeaf{k2, v2}))
    case True{} True{} MLeaf{+k, +v} MLeaf{+k2, +v2}:
      pick_hi(bitB(key, pos), look(Map.ins.splice(&2, Unit, p, key, x, MLeaf{k2, v2}), key), look(MLeaf{k, v}, key), key, eb, splice_key(p, key, x, MLeaf{k2, v2}))
    case True{} True{} MNode{+q, +c, +d} MLeaf{+k2, +v2}:
      pick_hi(bitB(key, pos), look(Map.ins.splice(&2, Unit, p, key, x, MLeaf{k2, v2}), key), look(MNode{q, c, d}, key), key, eb, splice_key(p, key, x, MLeaf{k2, v2}))
    case True{} True{} MTip{} MNode{+q2, +c2, +d2}:
      pick_hi(bitB(key, pos), look(Map.ins(&2, Unit, MNode{q2, c2, d2}, key, x, p), key), look(MTip{}, key), key, eb, ihhi)
    case True{} True{} MLeaf{+k, +v} MNode{+q2, +c2, +d2}:
      pick_hi(bitB(key, pos), look(Map.ins(&2, Unit, MNode{q2, c2, d2}, key, x, p), key), look(MLeaf{k, v}, key), key, eb, ihhi)
    case True{} True{} MNode{+q, +c, +d} MNode{+q2, +c2, +d2}:
      pick_hi(bitB(key, pos), look(Map.ins(&2, Unit, MNode{q2, c2, d2}, key, x, p), key), look(MNode{q, c, d}, key), key, eb, ihhi)

def ins_key(m: Map<&2, Unit>, +key: String, +x: Unit, +p: Nat) -> {look(Map.ins(&2, Unit, m, key, x, p), key) == Some{key} : Maybe<&2, String>}:
  match m:
    case MTip{}:
      {==}
    case MLeaf{+k, +v}:
      splice_key(p, key, x, MLeaf{k, v})
    case MNode{+pos, +lo, +hi}:
      %bit_ate(key, pos) : {look(Map.ins.go(&2, Unit, MNode{pos, lo, hi}, x, p, _, Nat.is_lt(pos, p)), key) == Some{key} : Maybe<&2, String>}
      ik_node(Nat.is_lt(pos, p), bitB(key, pos), pos, lo, hi, key, x, p, {==}, ins_key(lo, key, x, p), ins_key(hi, key, x, p))

def has_true(+m: Map<&2, Unit>, +key: String, e: {True{} == hsnd(m, key) : Bool}) -> {True{} == mf(look(m, key), key) : Bool}:
  Equal.trans(Bool, True{}, hsnd(m, key), mf(look(m, key), key), e, has_look(m, key))

# --- setToList ---------------------------------------------------------------

def in_keys_acc(t: Map<&2, Unit>, -y: String, -acc: List<&2, String>, i: List.in(String, y, acc)) -> List.in(String, y, Map.keys.go(&2, Unit, t, acc)):
  match t:
    case MTip{}:
      i
    case MLeaf{k, v}:
      Inr{i}
    case MNode{p, lo, hi}:
      in_keys_acc(lo, y, Map.keys.go(&2, Unit, hi, acc), in_keys_acc(hi, y, acc, i))

def cons_eq(+y: String, +k: String, -acc: List<&2, String>, e: {True{} == ceq(y, k) : Bool}) -> {y <> acc == k <> acc : List<&2, String>}:
  %ceq_eq(y, k, e) : {y <> acc == _ <> acc : List<&2, String>}
  {==}

def tl_node(
  b: Bool, lo: Map<&2, Unit>, -hi: Map<&2, Unit>, -y: String, -acc: List<&2, String>,
  e: {True{} == mf(Bool.pick(Maybe<&2, String>, b, look(hi, y), look(lo, y)), y) : Bool},
  flo: {True{} == mf(look(lo, y), y) : Bool} -> List.in(String, y, Map.keys.go(&2, Unit, lo, Map.keys.go(&2, Unit, hi, acc))),
  fhi: {True{} == mf(look(hi, y), y) : Bool} -> List.in(String, y, Map.keys.go(&2, Unit, hi, acc))
) -> List.in(String, y, Map.keys.go(&2, Unit, lo, Map.keys.go(&2, Unit, hi, acc))):
  match b:
    case False{}:
      flo(e)
    case True{}:
      in_keys_acc(lo, y, Map.keys.go(&2, Unit, hi, acc), fhi(e))

def to_list_go(t: Map<&2, Unit>, +y: String, +acc: List<&2, String>, e: {True{} == mf(look(t, y), y) : Bool}) -> List.in(String, y, Map.keys.go(&2, Unit, t, acc)):
  match t:
    case MTip{}:
      C.tf_absurd(List.in(String, y, acc), e)
    case MLeaf{+k, v}:
      Inl{cons_eq(y, k, acc, e)}
    case MNode{+p, +lo, +hi}:
      tl_node(bitB(y, p), lo, hi, y, acc, e,
        q => to_list_go(lo, y, Map.keys.go(&2, Unit, hi, acc), q),
        q => to_list_go(hi, y, acc, q))

def SetLaws.setToList(st, y, p):
  +s = st
  +k = y
  to_list_go(s, k, [], has_true(s, k, p))

# --- setHasAdd -----------------------------------------------------------------

def mf_some(-A: Maybe<&2, String>, +key: String, e: {A == Some{key} : Maybe<&2, String>}) -> {True{} == mf(A, key) : Bool}:
  %Equal.sym(Maybe<&2, String>, A, Some{key}, e) : {True{} == mf(_, key) : Bool}
  ceq_refl(key)

def kput(
  +m: Map<&2, Unit>, +key: String, +k: String,
  ee: E(look(Map.put(&2, Unit, m, key, Unit{}), key), look(m, key), key),
  ef: {look(m, key) == Some{k} : Maybe<&2, String>},
  er: {cmpo(String.cmp(key, k)) == EQ{} : Cmp}
) -> {True{} == mf(look(Map.put(&2, Unit, m, key, Unit{}), key), key) : Bool}:
  match ee:
    case Inr{e}:
      mf_some(look(Map.put(&2, Unit, m, key, Unit{}), key), key, e)
    case Inl{e}:
      %Equal.sym(Maybe<&2, String>, look(Map.put(&2, Unit, m, key, Unit{}), key), Some{k}, Equal.trans(Maybe<&2, String>, look(Map.put(&2, Unit, m, key, Unit{}), key), look(m, key), Some{k}, e, ef)) : {True{} == mf(_, key) : Bool}
      %Equal.sym(Cmp, cmpo(String.cmp(key, k)), EQ{}, er) : {True{} == Cmp.is_eq(_) : Bool}
      {==}

def kf(
  r: (String & String) & Cmp, +m: Map<&2, Unit>, +key: String, +k: String,
  ef: {look(m, key) == Some{k} : Maybe<&2, String>},
  er: {cmpo(String.cmp(key, k)) == cmpo(r) : Cmp}
) -> {True{} == mf(look(Map.set.fin.go(&2, Unit, m, key, Unit{}, r), key), key) : Bool}:
  ((a, b), c) = r
  match c:
    case EQ{}:
      kput(m, key, k, put_look(m, key, Unit{}, key), ef, er)
    case LT{}:
      mf_some(look(Map.ins(&2, Unit, m, key, Unit{}, Map.diff(a, b)), key), key, ins_key(m, key, Unit{}, Map.diff(a, b)))
    case GT{}:
      mf_some(look(Map.ins(&2, Unit, m, key, Unit{}, Map.diff(a, b)), key), key, ins_key(m, key, Unit{}, Map.diff(a, b)))

def kg(f: Maybe<&2, String>, +m: Map<&2, Unit>, +key: String, ef: {look(m, key) == f : Maybe<&2, String>}) -> {True{} == mf(look(Map.set.go(&2, Unit, Unit{}, (m, (key, f))), key), key) : Bool}:
  match f:
    case None{}:
      ceq_refl(key)
    case Some{+k}:
      kf(String.cmp(key, k), m, key, k, ef, {==})

def key_add(+m: Map<&2, Unit>, +key: String) -> {True{} == mf(look(Set.add(m, key), key), key) : Bool}:
  %seek_ate(m, key) : {True{} == mf(look(Map.set.go(&2, Unit, Unit{}, _), key), key) : Bool}
  kg(look(m, key), m, key, {==})

def SetLaws.setHasAdd(st, x):
  +s = st
  +k = x
  Equal.trans(Bool, True{}, mf(look(Set.add(s, k), k), k), hsnd(Set.add(s, k), k), key_add(s, k), Equal.sym(Bool, hsnd(Set.add(s, k), k), mf(look(Set.add(s, k), k), k), has_look(Set.add(s, k), k)))

# --- setAddSound ---------------------------------------------------------------

def sound_fin(
  +st: Map<&2, Unit>, +x: String, +y: String,
  ee: E(look(Set.add(st, x), y), look(st, y), x),
  q1: {True{} == mf(look(Set.add(st, x), y), y) : Bool}
) -> ({y == x : String} | {True{} == Set.has2(st, y) : Bool}):
  match ee:
    case Inl{e}:
      Inr{Equal.trans(Bool, True{}, mf(look(Set.add(st, x), y), y), hsnd(st, y), q1,
        Equal.trans(Bool, mf(look(Set.add(st, x), y), y), mf(look(st, y), y), hsnd(st, y),
          Equal.cong(Maybe<&2, String>, Bool, z => mf(z, y), look(Set.add(st, x), y), look(st, y), e),
          Equal.sym(Bool, hsnd(st, y), mf(look(st, y), y), has_look(st, y))))}
    case Inr{e}:
      Inl{ceq_eq(y, x, Equal.trans(Bool, True{}, mf(look(Set.add(st, x), y), y), mf(Some{x}, y), q1,
        Equal.cong(Maybe<&2, String>, Bool, z => mf(z, y), look(Set.add(st, x), y), Some{x}, e)))}

def SetLaws.setAddSound(st, x, y, p):
  +s = st
  +k = x
  +w = y
  sound_fin(s, k, w, add_look(s, k, w), has_true(Set.add(s, k), w, p))