import FiniteCore

namespace A238822Even.FiniteRelations
open Lean.Grind A401089 RootCharacterSum PolynomialFrobenius SmallRootTable
attribute [local instance] Ring.intCast Semiring.natCast
variable {A : Type} [CommRing A]

theorem pairTriple_bounded {m shift a b c : Nat} (hm : 0<m)
    (ha : a<m) (hb : b<m) (hc : c<m) :
    ∀ j ∈ pairTriple m shift a b c, j<m := by
  intro j h
  simp only [pairTriple,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ha
  · exact Nat.mod_lt _ hm
  · exact hb
  · exact Nat.mod_lt _ hm
  · exact hc
  · exact Nat.mod_lt _ hm

theorem transfer_self_necessity (d shift a b c : Nat) (hd : d=1∨d=5)
    (l : List Int)
    (tab : ∀ j, j<6*d → lookup l j=packed d j)
    (aB : a<6*d) (bB : b<6*d) (cB : c<6*d)
    (cert : selfImp l (6*d) shift a b c=true)
    (x : A) (hx : IsExactRoot x (6*d))
    (hInt : ∀ z : Int, z≠0 → (z:A)≠0)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (hz : sumR (pairTriple (6*d) shift a b c) (fun j => x^j)=0) :
    explained (6*d) shift (pairTriple (6*d) shift a b c)=true := by
  let ts := pairTriple (6*d) shift a b c
  have bd : ∀ j∈ts, j<6*d := pairTriple_bounded (by omega) aB bB cB
  have he : ts.map (lookup l)=ts.map (packed d) := List.map_congr_left (fun j hj=>tab j (bd j hj))
  have hz' := (root_sum_iff_packed d hd x hx hInt dom ts (by simp [ts,pairTriple]) bd).mpr hz
  have hw : (ts.map (lookup l)).sum=0 := by rw [he,hz']
  change (if (ts.map (lookup l)).sum=0 then explained (6*d) shift ts else true)=true at cert
  simpa only [ite_eq_left hw] using cert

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
