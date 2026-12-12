import SmallRootTable

namespace A238822Even.FiniteRelations

open SmallRootTable

def table6 : List Int := [1,128,127,-1,-128,-127]
def table30 : List Int :=
  [1,128,16384,2097152,268435456,34359738368,4398046511104,562949953421312,
   -562915323150465,567347997818881,34359738367,4398046510976,562949953404928,
   -562915325247617,567347729383425,-1,-128,-16384,-2097152,-268435456,
   -34359738368,-4398046511104,-562949953421312,562915323150465,
   -567347997818881,-34359738367,-4398046510976,-562949953404928,
   562915325247617,-567347729383425]

def lookup (l : List Int) (i : Nat) : Int := l[i]?.getD 0

theorem table6_correct : ∀ j : Fin 6, lookup table6 j.val=packed 1 j.val := by decide

theorem table30_correct : ∀ j : Fin 30, lookup table30 j.val=packed 5 j.val := by decide

def bagSame (m : Nat) (a b : List Nat) : Bool :=
  (List.range m).all (fun i => a.count i == b.count i)

def stepStable (m step : Nat) (ts : List Nat) : Bool :=
  (List.range m).all (fun i => ts.count i == ts.count ((i+step)%m))

def pairTriple (m shift a b c : Nat) : List Nat :=
  [a, (2*m-shift-a)%m, b, (2*m-shift-b)%m, c, (2*m-shift-c)%m]

def ex0 : List Nat := [5,6,12,18,24,25]
def ex15 : List Nat := [20,21,27,3,9,10]

def explained (m shift : Nat) (ts : List Nat) : Bool :=
  stepStable m (m/2) ts ||
  stepStable m (m/3) ts ||
  ((m==30 && shift==0) && (bagSame 30 ts ex0 || bagSame 30 ts ex15))

-- Only necessity is needed from the expensive self-conjugate table.
-- Sufficiency is supplied by the corresponding explicit root relations.
def selfImp (l : List Int) (m shift a b c : Nat) : Bool :=
  let ts := pairTriple m shift a b c
  if (ts.map (lookup l)).sum=0 then explained m shift ts else true

def cyclicThree (m a b c : Nat) : Bool :=
  ((b==(a+m/3)%m) && (c==(a+2*(m/3))%m)) ||
  ((c==(a+m/3)%m) && (b==(a+2*(m/3))%m))

def tripleCheck (l : List Int) (m a b c : Nat) : Bool :=
  decide (lookup l a+lookup l b+lookup l c=0) == cyclicThree m a b c

def pairCheck (l : List Int) (m a b : Nat) : Bool :=
  decide (lookup l a+lookup l b=0) == decide (b=(a+m/2)%m)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem self6_necessity :
    ∀ (shift : Fin 2) (a b c : Fin 6), selfImp table6 6 shift.val a.val b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem short6 :
    (∀ (a b : Fin 6), pairCheck table6 6 a.val b.val=true) ∧
    (∀ (a b c : Fin 6), tripleCheck table6 6 a.val b.val c.val=true) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem short30_pair :
    ∀ (a b : Fin 30), pairCheck table30 30 a.val b.val=true := by
  decide +kernel

end A238822Even.FiniteRelations

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a}"
      count := count + 1
  logInfo m!"audited {count} local declarations"
