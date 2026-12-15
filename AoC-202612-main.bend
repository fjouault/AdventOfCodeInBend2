# https://adventofcode.com/2026/day/12

import Base
import ./AoC-202612-data.bend as D
import ./Grid.bend as Grid
import ./Re.bend as Re
import ./MyResult.bend as MyResult
import ./Map.bend as Map
import ./List.bend as List
import ./Pair2.bend as Pair2
import ./debug.bend as Debug

def Grid()->Data: 
  Grid.Grid

def MyResult(-a: Quant,-A: Kind(a))->Kind(a):
  MyResult.MyResult(a,A)

def Pair2(-A: Data, -B: Data)->Data:
  Pair2.Pair2(A,B)

type Room is Data:
  Room{name: String, rec: Grid, mun: Grid}

def Room.name(self: Room)->String:
  match self:
    case Room{name, rec, mun}:
      name

def Room.show(self: Room)->String:
  match self:
    case Room{name, rec, mun}:
      "Room{"++name++",\n"++
      Grid.show2(Some{rec})++",\n"++
      Grid.show2(Some{mun})++"}"

def World()->Data:
  Map<&2,Room>

def World.show(self: World)->String:
  Map.show(
    Room, Room.show, self
  )

def Room.from_match2(
  m: Re.Match2
)->MyResult(&2,Room): 
  match m:
    case [_,Some{name}, Some{rec}, Some{mun}]:
      do MyResult<&2, Room>:
        rec: Grid <- Grid.parse(rec)
        mun: Grid <- Grid.parse(mun)
        Done{Room{name,rec,mun}}
    case _:
      Fail{
        "error parsing Room from match: "++
        Re.Match2.show(m)
      }

def World.parse(+s: String)->MyResult(&2, World):
  do MyResult<&2, World>:
    +gridre: String = "([^\n]+(?:\n[^\n]+)+)"
    +re: Re.Regex <- Re.compile(
      "Room \"([^\"]*)\":

"++gridre++"

"++gridre
    )
    ms: +List<Re.Match2> = Re.find_all2(re,s)
    #Fail{Re.Match2.show(m)}
    rooms: +List<Room> <- MyResult.s.map2(
      Re.Match2,Room,
      Room.from_match2,ms
    )
    Done{Map.from_list(
      &2,Room,
      List.map2(
        Room,Pair2(String,Room),
        r=>
          +r = r
          Tuple{Room.name(r),r},
        rooms
      )
    )}

def main()->IO(Unit):
  do IO<Unit>:
    IO.print(MyResult.show(
      &2,World,World.show,
      World.parse(
       # D.test1
        D.data1
      )
    ))