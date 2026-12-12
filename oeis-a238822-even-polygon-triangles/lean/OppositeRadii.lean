import PairSums

namespace A238822Even

def Opposite (k : Nat) (r : Triple) : Prop :=
  (r.1=3*k ∧ r.2.1+r.2.2=6*k) ∨
  (r.2.1=3*k ∧ r.1+r.2.2=6*k) ∨
  (r.2.2=3*k ∧ r.1+r.2.1=6*k)

def opp (k : Nat) (tag : Fin 3) (i : Nat) : Triple :=
  if tag=0 then (3*k,k+2*i,5*k-2*i)
  else if tag=1 then (k+2*i,3*k,5*k-2*i)
  else (k+2*i,5*k-2*i,3*k)

private theorem tag_cases : ∀ a : Fin 3,a=0∨a=1∨a=2 := by decide

theorem opposite_sound {k i : Nat} (hk : 0<k) (hi : i≤2*k) (tag : Fin 3) :
    Proper (2*k) (opp k tag i) ∧ PairBounds (2*k) (opp k tag i) ∧
    SameParity (opp k tag i) ∧ Opposite k (opp k tag i) := by
  rcases tag_cases tag with rfl|rfl|rfl <;>
    simp [opp,Proper,PairBounds,SameParity,Opposite] <;> omega

theorem opposite_injective {k i j : Nat} {a b : Fin 3}
    (hi : i≤2*k) (_hj : j≤2*k)
    (ha : a≠0→i≠k) (hb : b≠0→j≠k)
    (eq : opp k a i=opp k b j) : a=b ∧ i=j := by
  rcases tag_cases a with rfl|rfl|rfl <;> rcases tag_cases b with rfl|rfl|rfl <;>
    simp [opp,Prod.mk.injEq] at eq ha hb ⊢ <;> omega

theorem opposite_complete {k : Nat} {r : Triple} (pb : PairBounds (2*k) r)
    (par : SameParity r) (o : Opposite k r) :
    ∃ tag : Fin 3, ∃ i : Nat, i≤2*k ∧ (tag≠0 → i≠k) ∧ opp k tag i = r := by
  rcases r with ⟨a,b,c⟩
  rcases pb with ⟨p0,p1,p2,p3,p4,p5⟩
  rcases par with ⟨q0,q1⟩
  dsimp at p0 p1 p2 p3 p4 p5 q0 q1
  rcases o with ⟨ea,ec⟩|⟨eb,ec⟩|⟨ec,eb⟩
  · dsimp at ea ec
    refine ⟨0,(b-k)/2,by omega,by simp,?_⟩
    simp [opp,Prod.mk.injEq]
    omega
  · dsimp at eb ec
    by_cases e : a=3*k
    · refine ⟨0,k,by omega,by simp,?_⟩
      simp [opp,Prod.mk.injEq]
      omega
    · refine ⟨1,(a-k)/2,by omega,by omega,?_⟩
      simp [opp,Prod.mk.injEq]
      omega
  · dsimp at ec eb
    by_cases e : a=3*k
    · refine ⟨0,k,by omega,by simp,?_⟩
      simp [opp,Prod.mk.injEq]
      omega
    · refine ⟨2,(a-k)/2,by omega,by omega,?_⟩
      simp [opp,Prod.mk.injEq]
      omega

end A238822Even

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
