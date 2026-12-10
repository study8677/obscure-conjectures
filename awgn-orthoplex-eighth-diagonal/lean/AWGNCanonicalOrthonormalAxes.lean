import AWGNHouseholderCanonicalization
import AWGNPackedPairSiteMass

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec dot_comm dot_sub)

theorem orthonormal_axes_can_be_canonical {m g : Nat} (A : Fin m→Fin (m+g)→R)
    (hu : ∀ i,dot (A i) (A i)=1) (h : ∀ i j,i≠j→dot (A i) (A j)=0) :
    ∃ F : FixedOrthogonalMap (m+g), ∀ i,F.run (A i)=basisVec (Fin.castAdd g i) := by
  classical
  have aux (n : Nat) (hn : n≤m) :
      ∃ F : FixedOrthogonalMap (m+g), ∀ i : Fin m,i.val<n→F.run (A i)=basisVec (Fin.castAdd g i) := by
    induction n with
    | zero => exact ⟨FixedOrthogonalMap.identity _,fun i hi=>False.elim (by omega)⟩
    | succ n ih =>
      obtain ⟨G,old⟩ := ih (by omega)
      let k : Fin m := ⟨n,by omega⟩
      let a := G.run (A k)
      let b : Fin (m+g)→R := basisVec (Fin.castAdd g k)
      have bn : dot b b=1 := by dsimp [b];rw [basis_dot_eq_iff];simp
      have an : dot a a=1 := (G.dot_preserve _ _).trans (hu k)
      by_cases eq : a=b
      · refine ⟨G,fun i hi=>?_⟩
        by_cases ei : i=k
        · subst i
          exact eq
        · have J : i.val≠n := fun H=>ei (Fin.ext H)
          exact old i (by omega)
      · let z := fun j=>a j-b j
        have ⟨hz,hmap⟩ := householder_maps_equal_norms a b (an.trans bn.symm) eq
        let F := FixedOrthogonalMap.compose (householderMap z hz) G
        refine ⟨F,fun i hi=>?_⟩
        by_cases ei : i=k
        · subst i
          exact hmap
        · have I : i.val≠n := fun H=>ei (Fin.ext H)
          have J := old i (by omega)
          have az : dot (G.run (A i)) a=0 := (G.dot_preserve _ _).trans (h i k ei)
          have bz : dot (G.run (A i)) b=0 := by
            rw [J]
            unfold b
            rw [basis_dot_eq_iff]
            have ne : (Fin.castAdd g k : Fin (m+g))≠Fin.castAdd g i := by
              intro E
              apply ei
              apply Fin.ext
              exact (congrArg (fun i : Fin (m+g)=>i.val) E).symm
            simp [ne]
          have ez : dot (G.run (A i)) z=0 := by
            unfold z
            rw [dot_sub,az,bz]
            grind
          change householder z (G.run (A i))=_
          rw [householder_fixes_orthogonal _ _ ez,J]
  obtain ⟨G,HG⟩ := aux m (by omega)
  exact ⟨G,fun i=>HG i i.isLt⟩

theorem fixed_orthogonal_map_zero {d : Nat} (F : FixedOrthogonalMap d) :
    F.run (fun _=>0)=fun _=>0 := by
  have H := F.dot_preserve (fun _=>0) (fun _=>0)
  have E : dot (fun _ : Fin d=>(0:R)) (fun _=>0)=0 := by
    unfold dot
    simp [AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
  rw [E] at H
  exact funext (AwgnFieldProjection.dot_self_eq_zero _ H)

theorem fixed_orthogonal_map_pair_center {d : Nat} (F : FixedOrthogonalMap d) (x y : Fin d→R) :
    F.run (pairCenter x y)=pairCenter (F.run x) (F.run y) := by
  have e (u v : Fin d→R) : pairCenter u v=vectorMix u v (1/2) (1/2) := by
    funext j
    unfold pairCenter vectorMix
    grind
  rw [e,e,F.mix_preserve]

theorem fixed_orthogonal_map_pair_axis {d : Nat} (F : FixedOrthogonalMap d) (x y : Fin d→R) :
    F.run (pairAxis x y)=pairAxis (F.run x) (F.run y) := by
  have e (u v : Fin d→R) : pairAxis u v=vectorMix u v (1/2) (-1/2) := by
    funext j
    unfold pairAxis vectorMix
    grind
  rw [e,e,F.mix_preserve]

theorem fixed_orthogonal_map_scale {d : Nat} (F : FixedOrthogonalMap d) (x : Fin d→R) (c : R) :
    F.run (fun j=>c*x j)=fun j=>c*F.run x j := by
  have G := F.mix_preserve x x c 0
  have e (u : Fin d→R) : vectorMix u u c 0=fun j=>c*u j := by
    funext j
    unfold vectorMix
    grind
  rwa [e,e] at G

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
