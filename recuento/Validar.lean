import Std

/-! Runtime verifier, not used by any proof. The proposition checked at
a terminal triple is the one in Pares.Cut (Catorce.lean). -/
namespace Audit
abbrev Mat := Array Int
def atM (a : Mat) (i j : Nat) := a[14*i+j]!
def dot (a b : Mat) (i j : Nat) : Int := Id.run do
  let mut d := 0
  for k in [:14] do d := d + atM a i k * atM b j k
  return d
def require (test : Bool) (what : String) : IO Unit :=
  unless test do throw <| IO.userError what

def check (a u : Mat) : IO Bool := do
  require (u.size == 196 && a.size == 196) "length"
  let mut z := 0
  let mut masks : Array Nat := #[]
  let mut gram : Array Int := #[]
  for i in [:14] do
    let mut m := 0
    let mut s := 0
    for j in [:14] do
      let v := atM u i j
      require (v == atM u j i && v.natAbs ≤ 1) "symmetry U"
      require (atM a i j == atM a j i && (atM a i j).natAbs ≤ 1) "symmetry A"
      require (dot a a i j == (if i == j then 4 else 0)) "A²"
      require (dot a u i j + dot u a i j == 0) "AU + UA"
      let d := dot u u i j
      require (i == j || d ≤ 0) "U²"
      gram := gram.push d
      s := s + v
      if v == 0 then
        z := z+1
        m := m + 2^j
    require (s == 0) "U1"
    masks := masks.push m
  if [12,36,44,52,56].contains z then return false
  require (z == 60) "weight"
  for i in [:14] do
    for j in [:i] do
      if atM gram i j != 0 then continue
      let m := masks[i]! &&& masks[j]!
      if m == 0 then continue
      let y := m &&& (m-1)
      if y == 0 || y &&& (y-1) != 0 then continue
      for k in [:j] do
        if atM gram i k == 0 && atM gram j k == 0 &&
            masks[i]! &&& masks[k]! == m && masks[j]! &&& masks[k]! == m then
          return true
  throw <| IO.userError "no common pair of columns"

def rows (path : String) : IO (Array String) := do
  return ((← IO.FS.readFile path).splitOn "\n" |>.filter (· != "")).toArray

def run (dir : String) : IO Unit := do
  let cases ← rows (dir ++ "/signos14.txt")
  let us ← rows (dir ++ "/U14.txt")
  require (cases.size == 1198 && us.size == 2660) "size"
  let mut verified := 0
  let mut prev := ""
  let mut cache : Std.HashMap Nat Mat := {}
  for row in us do
    require (prev < row) "unsorted or duplicate"
    prev := row
    let [num,code] := row.splitOn " " | throw <| IO.userError "columns"
    let some i := num.toNat? | throw <| IO.userError "index"
    require (i < cases.size) "out of range"
    if !cache.contains i then
      let a := ((cases[i]!.splitOn " ").drop 2).map (fun x => x.toInt?.getD 99)
      cache := cache.insert i a.toArray
    let u := code.toList.map (fun c => if c == '-' then (-1:Int) else if c == '+' then 1
        else if c == '0' then 0 else 99)
    if ← check cache[i]! u.toArray then verified := verified + 1
  require (verified == 1536 && cache.size == 17) "totals"
  IO.println s!"17 orientations, 2660 distinct entries, {us.size-verified} weights, {verified} triples, 0 survivors"
end Audit

def main (args : List String) : IO Unit := Audit.run (args.headD "datos")
