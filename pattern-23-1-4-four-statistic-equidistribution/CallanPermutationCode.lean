import ThetaInverseCode

namespace PoweredCatalan.CallanGrowth

def insertOrdered (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if x≤y then x::y::ys else y::insertOrdered x ys

def ordered : List Nat → List Nat
  | [] => []
  | x::xs => insertOrdered x (ordered xs)

def standard (w : List Nat) : List Nat :=
  let u := ordered w
  w.map fun x => u.idxOf x + 1

def sourceSplit (p : List Nat) : List Nat × List Nat :=
  let i := p.idxOf 1
  (p.take i,p.drop (i+1))

def sourceAttach (L : List Nat) (n : Nat) (U V : Forest) : Forest :=
  let l := ordered L
  if L.isEmpty then U.app (.cons (.node n .nil) .nil)
  else
    let childRoot := (l[0]?.getD 0) - 1
    let mapping := fun x => if x=L.length then n else (l[x]?.getD 0) - 1
    U.app (.cons (.node childRoot (V.relabel mapping)) .nil)

/-- Source minimum split. Fuel is taken to be the length of the input;
the size parameter used for theta itself is always the local right length. -/
def psiFuel : Nat → List Nat → Forest
  | 0,_ => .nil
  | _,[] => .nil
  | fuel+1,p =>
    let (L,R) := sourceSplit p
    let u := theta R.length (psiFuel fuel (standard R))
    let r := ordered R
    let U := u.relabel (fun x => (r[x-1]?.getD 0) - 1)
    let V := psiFuel fuel (standard L)
    sourceAttach L p.length U V

def psi (p : List Nat) : Forest := psiFuel p.length p

def sourceUnattach (f : Forest) (n : Nat) : Option (List Nat × Forest × List Nat × Forest) :=
  match f.popLast with
  | none => none
  | some (U,(.node x V)) =>
    let r := ordered U.labels
    let vs := ordered (x::V.labels)
    let l := vs.filter (· != n)
    let Vstd := V.relabel (fun y => vs.idxOf y)
    let Ustd := U.relabel (fun y => r.idxOf y + 1)
    some (l.map Nat.succ,Vstd,r.map Nat.succ,Ustd)

def liftRanks (r : List Nat) (p : List Nat) : List Nat :=
  p.map fun x => (r[x-1]?.getD 0)

def lambdaFuel : Nat → Forest → List Nat
  | 0,_ => []
  | fuel+1,t =>
    match sourceUnattach t t.labels.length with
    | none => []
    | some (l,V,r,U) =>
      liftRanks l (lambdaFuel fuel V) ++ [1] ++ liftRanks r (lambdaFuel fuel (phi r.length U))

def lambda (f : Forest) : List Nat := lambdaFuel f.labels.length f

mutual
  def Tree.eqB : Tree → Tree → Bool
    | .node x C,.node y D => (x==y) && C.eqB D
  def Forest.eqB : Forest → Forest → Bool
    | .nil,.nil => true
    | .cons a u,.cons b v => a.eqB b && u.eqB v
    | _,_ => false
end

mutual
  theorem Tree.eqB_iff (a b : Tree) : a.eqB b=true ↔ a=b := by
    cases a with
    | node x t =>
      cases b with
      | node y u =>
        simp [Tree.eqB,Forest.eqB_iff t u]
  theorem Forest.eqB_iff (u v : Forest) : u.eqB v=true ↔ u=v := by
    cases u with
    | nil => cases v <;> simp [Forest.eqB]
    | cons a u =>
      cases v with
      | nil => simp [Forest.eqB]
      | cons b v => simp [Forest.eqB,Tree.eqB_iff a b,Forest.eqB_iff u v]
end

def growAll (f : Forest) : List Forest :=
  let k := f.len
  addLeaf f :: (List.range k).flatMap fun j =>
    let c := j+1
    (List.range (k-j)).map fun i => addInternal f i c

def callanEnumerate : Nat → List Forest
  | 0 => [.nil]
  | n+1 => (callanEnumerate n).flatMap growAll

def degreeAgree (n : Nat) (f : Forest) : Bool :=
  let p := theta n f
  (p.len == f.len) && (p.score none == f.score none)

def sourceRoundTrip (n : Nat) (f : Forest) : Bool :=
  (phi n (theta n f)).eqB f && (psi (lambda f)).eqB f && degreeAgree n f

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
/-- Finite independent executable regression only, not the inverse theorem. -/
theorem source_through_four :
    (List.range 5).all (fun n => (callanEnumerate n).all (sourceRoundTrip n)) = true := by decide

end PoweredCatalan.CallanGrowth
