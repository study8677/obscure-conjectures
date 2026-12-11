import AWGNMixedCompactIndependentDrop
import AWGNActiveSupportHasTwo
import AWGNPhysicalPairSingletonOwnerUnion

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 17000000 in
theorem two_compact_rows_dim_dispatch {n r f d : Nat}
    (sz : n+d=r) (W : Fin n→Fin r→R) (WI : CoordinateIndependent W)
    (M P : Nat→Fin (2+f)→Fin r→R)
    (a : Fin (2+f)→Fin r→R) (w : Nat→Fin (2+f)→R) (Ω : Fin (2+f)→R) (K : R)
    (w0 : ∀ t i,0≤w t i) (Ω0 : ∀ i,0≤Ω i)
    (wl : ∀ i,RealConverges (fun t=>w t i) (Ω i))
    (al : ∀ i j,RealConverges (fun t=>w t i*P t i j) (a i j))
    (an : ∀ i j,dot (W i) (a j)=0)
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (M t i) (M t j)) (fun t=>dot (P t i) (P t j)) K)
    (nz : ∀ i,Ω i=0→∃ j,a i j≠0)
    (nf : ∀ i : Fin f,0<Ω (Fin.natAdd 2 i)) :
    HasTargetDotEdges (2+f-d) M ∨ (Ω 0=0 ∧ Ω 1=0) := by
  classical
  by_cases ee : Ω 0=0 ∧ Ω 1=0
  · exact Or.inr ee
  left
  have one i j (iz : Ω i=0) (jz : Ω j=0) : i=j := by
    have h (i : Fin (2+f)) (z : Ω i=0) : i=0 ∨ i=1 := by
      refine Fin.addCases (motive:=fun i=>Ω i=0→i=0 ∨ i=1) ?_ ?_ i z
      · intro i _
        have b := i.isLt
        by_cases q : i.val=0
        · exact Or.inl (Fin.ext q)
        · exact Or.inr (Fin.ext (by
            change i.val=(1:Fin (2+f)).val
            have G : (1:Fin (2+f)).val=1 := by
              change 1%(2+f)=1
              exact Nat.mod_eq_of_lt (by omega)
            rw [G]
            omega))
      · intro i z
        have n := nf i
        grind only
    rcases h i iz with rfl|rfl <;> rcases h j jz with rfl|rfl
    · rfl
    · exact False.elim (ee ⟨iz,jz⟩)
    · exact False.elim (ee ⟨jz,iz⟩)
    · rfl
  let b : Fin 0→Fin r→R := fun i=>Fin.elim0 i
  have result := mixed_compact_target_of_independent_zero_profiles (d:=d) (g:=0) sz W WI M P a b w Ω K w0 Ω0
    wl al an (fun _ i=>Fin.elim0 i) (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i) rel
  have ind z (I : Fin z→Fin (2+f)) (ii : Function.Injective I) (iw : ∀ i,Ω (I i)=0) :
      CoordinateIndependent (AwgnFieldProjection.joinVectors b (fun i=>a (I i))) := by
    let y : Fin z→Fin 1 := fun _=>0
    have yi : Function.Injective y := fun i j _=>ii (one _ _ (iw i) (iw j))
    have cap := fin_injective_length_le y yi
    cases z with
    | zero => exact fun _ _ i=>Fin.elim0 i
    | succ z =>
      have zz : z=0 := by omega
      subst z
      let H := AwgnFieldProjection.joinVectors b (fun i=>a (I i))
      obtain ⟨j,jn⟩ := nz (I 0) (iw 0)
      have J : H 0 j≠0 := by
        rw [show (0:Fin (0+1))=Fin.natAdd 0 (0:Fin 1) from Fin.ext rfl]
        simpa only [H,AwgnFieldProjection.joinVectors,Fin.addCases_right] using jn
      intro c rel i
      have R0 := rel j
      change AwgnFieldProjection.finSum (fun k : Fin (0+1)=>c k*H k j)=0 at R0
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at R0
      have E : i=0 := Fin.ext (by have hi:=i.isLt; change i.val<1 at hi; change i.val=0; omega)
      rw [E]
      grind only
  exact result ind

set_option maxHeartbeats 17000000 in
theorem two_compact_rows_dim_dispatch_complete {n r f d : Nat}
    (sz : n+d=r) (W : Fin n→Fin r→R) (WI : CoordinateIndependent W)
    (M P : Nat→Fin (2+f)→Fin r→R)
    (a : Fin (2+f)→Fin r→R) (w : Nat→Fin (2+f)→R) (Ω : Fin (2+f)→R) (K : R)
    (w0 : ∀ t i,0≤w t i) (Ω0 : ∀ i,0≤Ω i)
    (wl : ∀ i,RealConverges (fun t=>w t i) (Ω i))
    (al : ∀ i j,RealConverges (fun t=>w t i*P t i j) (a i j))
    (an : ∀ i j,dot (W i) (a j)=0)
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (M t i) (M t j)) (fun t=>dot (P t i) (P t j)) K)
    (nz : ∀ i,Ω i=0→∃ j,a i j≠0)
    (nf : ∀ i : Fin f,0<Ω (Fin.natAdd 2 i)) :
    HasTargetDotEdges (2+f-d) M ∨ (Ω 0=0 ∧ Ω 1=0 ∧ ¬CoordinateIndependent (fun i : Fin 2=>a (Fin.castAdd f i))) := by
  classical
  rcases two_compact_rows_dim_dispatch sz W WI M P a w Ω K w0 Ω0 wl al an rel nz nf with H|⟨wz,uz⟩
  · exact Or.inl H
  by_cases independent : CoordinateIndependent (fun i : Fin 2=>a (Fin.castAdd f i))
  · left
    let V : Fin 0→Fin r→R := fun i=>Fin.elim0 i
    apply mixed_compact_target_of_independent_zero_profiles (d:=d) (g:=0) sz W WI M P a V w Ω K w0 Ω0
      wl al an (fun _ i=>Fin.elim0 i) (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i) rel
    intro z I Ii Iz
    let J : Fin (0+z)→Fin 2 := fun i=>
      ⟨(I (Fin.cast (Nat.zero_add z) i)).val,by
        have Q : ∀ i : Fin (2+f),Ω i=0→i.val<2 := by
          intro i
          refine Fin.addCases (motive:=fun i=>Ω i=0→i.val<2)
            (fun j _=>j.isLt) ?_ i
          intro j w
          have P := nf j
          grind only
        exact Q _ (Iz _)⟩
    have ji i j (h : J i=J j) : i=j := by
      have eq : I (Fin.cast (Nat.zero_add z) i)=I (Fin.cast (Nat.zero_add z) j) := Fin.ext (congrArg (fun x : Fin 2=>x.val) h)
      exact Fin.ext (congrArg (fun k : Fin z=>k.val) (Ii eq))
    have eq : (fun i=>a (Fin.castAdd f (J i)))=AwgnFieldProjection.joinVectors V (fun i=>a (I i)) := by
      funext i
      refine Fin.addCases (motive:=fun i=>a (Fin.castAdd f (J i))=AwgnFieldProjection.joinVectors V (fun i=>a (I i)) i)
        (fun i=>Fin.elim0 i) ?_ i
      intro j
      simp only [AwgnFieldProjection.joinVectors,Fin.addCases_right]
      have h : Fin.cast (Nat.zero_add z) (Fin.natAdd 0 j)=j := Fin.ext (Nat.zero_add _)
      apply congrArg a
      apply Fin.ext
      change (I (Fin.cast (Nat.zero_add z) (Fin.natAdd 0 j))).val=(I j).val
      rw [h]
    rw [←eq]
    exact independent_injective_owner_subframe _ independent J ji
  · exact Or.inr ⟨wz,uz,independent⟩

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
