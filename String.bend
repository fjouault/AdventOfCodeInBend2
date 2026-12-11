import Base
import ./lib.bend as L

def tcjoin.go(xs: +List<String>, +acc: String, +sep: String, first: Bool) -> String:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      tcjoin.go(
        t,
        String.append(
          h,
          L.If(
            String,
            first,
            _ => acc,
            _ => String.append(sep, acc)
          )
        ),
        sep,
        False{}
      )

def tcjoin(xs: +List<String>, sep: String) -> String:
  tcjoin.go(
    List.reverse(&2, String, xs),
    "",
    sep,
    True{}
  )

def tcsplit.go(s: String, +acc: +List<String>, +cur: String, +sep: Char) -> +List<String>:
  match s:
    case SNil{}:
      String.reverse(cur) <> acc
    case SCon{+c, +cs}:
      L.If(
        +List<String>,
        Char.is_eq(c, sep),
        _ => tcsplit.go(cs, String.reverse(cur) <> acc, "", sep),
        _ => tcsplit.go(cs, acc, SCon{c, cur}, sep)
      )

def tcsplit(s: String, sep: Char) -> +List<String>:
  List.reverse(
    &2,
    String,
    tcsplit.go(s, [], "", sep)
  )

def head(s: String, default: Char) -> Char:
  match s:
    case SNil{}:
      default
    case SCon{head, tail}:
      head

def tail(x: String) -> String:
  match x:
    case SNil{}:
      ""
    case SCon{head, tail}:
      tail

def replace(+f: Char, +t: Char, s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{+head, tail}:
      SCon{
        Bool.pick(
          Char,
          Char.is_eq(head, f),
          t,
          head
        ),
        replace(f, t, tail)
      }

def s()->Data:
  +List<String>

def s.show(self:s)->String:
  List.show(
    &2,String,x=>x,self
  )
    