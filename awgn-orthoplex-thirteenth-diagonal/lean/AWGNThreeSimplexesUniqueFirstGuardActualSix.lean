import AWGNThreeSimplexesFirstSingletonPolar
import AWGNThreeGuardUniqueActiveComplement
import AWGNThreeSimplexesTwoGuardProperFirstSix
import AWGNThreeGuardComplementRay
import AWGNDependentFamilyThreeGuardFullPolarRoutesSix
import AWGNFullTailAnyGuardFullSupportSix
import AWGNSimplexFamilyCompactPolarGeometryFiveSixResidual
import AWGNBoundedAnyFamilyFullPolarCone
import AWGNFullPolarDisjointActiveSupports

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 14000000 in
theorem three_simplexes_unique_first_guard_actual_six {m n f : Nat} (a : Fin 3→Nat)
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : (i : Fin 3)→Fin (a i+1)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (aa : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j a,F i≠A j a)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+6)→R)
    (az : ∀ i j,ω (A i j)=0)
    (l : (i : Fin 3)→Fin (a i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (D : Fin 3→CentroidBlock m) (dg : ∀ i,good (D i)) (dz : ∀ i,ω (D i)=0)
    (da : ∀ i j a,D i≠A j a) (df : ∀ i j,D i≠F j)
    (pick : Fin 3→Sigma (fun i : Fin 3=>Fin (a i+1)))
    (EI : CoordinateIndependent (fun i=>v (A (pick i).1 (pick i).2))) (DI : CoordinateIndependent (fun i=>v (D i)))
    (ED : ∀ i a j,dot (v (A i a)) (v (D j))=0)
    (Dn : ∀ i j,i≠j→dot (v (D i)) (v (D j))≤0)
    (pk : ∀ i,SimplexCompactCovering W W0 Z o good (A i) s K S v id)
    (ai : ∀ i,Function.Injective (A i)) (di : Function.Injective D)
    (ta : ∀ i,CoordinateIndependent (fun j : Fin (a i)=>v (A i j.succ)))
    (ready : ∀ i,(pk i).weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o good
      (A i) s K H Q S G fr v (pk i)))
    (i : Fin 3) (iz : (pk i).weight=0) (e : Fin 3) (c : R) (cp : 0<c)
    (ce : (pk i).val=(fun j=> -(c*v (D e) j)))
    (part : ∀ j,j≠e→dot (v (D j)) (v (D e))=0)
    (mp : ∀ j,j≠i→dot (v (D e)) (pk j).val=0)
    (y : Fin f→Fin (n+6)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (fp : ∀ j,dot (v (D e)) (y j)=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    let _ix := omitFamilyIndex i
    let _de := omitFamilyIndex e
    Nonempty (ThreeGroupTargetWitness good Z F) := by
  classical
  intro inv iw iv ix de
  have avoid j : ix j≠i := omitFamilyIndex_not i j
  have ixI : Function.Injective ix := omitFamilyIndex_inj i
  have deI : Function.Injective de := omitFamilyIndex_inj e
  have dea j : de j≠e := omitFamilyIndex_not e j
  let E := fun j=>v (A (pick j).1 (pick j).2)
  let H₁ := joinVectors W0 E
  let Hd := joinVectors H₁ (fun _ : Fin 1=>v (D e))
  let D₂ := fun j=>v (D (de j))
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have norm D (dg : good D) j : dot (W0 j) (v D)=0 := geom.2.1 _ dg _ _ (fun t=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (iv D dg) j
  have h₁ : CoordinateIndependent H₁ := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 EI
    (fun i j=>norm _ (ag (pick j).1 (pick j).2) i)
  have ep : 0<dot (v (D e)) (v (D e)) := by
    have Z := AwgnFieldProjection.dot_self_nonneg (v (D e))
    apply Classical.byContradiction
    intro no
    have Z0 : dot (v (D e)) (v (D e))=0 := by grind only
    let Wt : Fin 3→R := fun i=>if i=e then 1 else 0
    have E l : finSum (fun i=>Wt i*v (D i) l)=0 := by
      have eq : (fun i=>Wt i*v (D i) l)=(fun i=>if i=e then v (D e) l else 0) := by
        funext i
        by_cases h : i=e
        · subst i;simp only [Wt,ite_true,Lean.Grind.Semiring.one_mul]
        · simp only [Wt,h,ite_false,AwgnFieldToolkit.zero_mul]
      rw [eq,AwgnFieldProjection.finSum_single]
      exact AwgnFieldProjection.dot_self_eq_zero _ Z0 l
    have bad := DI Wt E e
    simp only [Wt,ite_true] at bad
    grind only
  have base j k : dot (H₁ j) (v (D k))=0 := Fin.addCases (motive:=fun j=>dot (H₁ j) (v (D k))=0)
    (fun j=>by simpa only [H₁,joinVectors,Fin.addCases_left] using norm _ (dg k) j)
    (fun j=>by simpa only [H₁,joinVectors,Fin.addCases_right,E] using ED (pick j).1 (pick j).2 k) j
  have HI : CoordinateIndependent Hd := AwgnFieldProjection.independent_orthogonal_join _ _ h₁
    (one_row_independent_of_positive _ ep) (fun j _=>base j e)
  have di₂ : CoordinateIndependent D₂ := independent_injective_owner_subframe _ DI de (fun _ _ eq=>deI eq)
  have HDo j k : dot (Hd j) (D₂ k)=0 := Fin.addCases (motive:=fun j=>dot (Hd j) (D₂ k)=0)
    (fun j=>by simpa only [Hd,joinVectors,Fin.addCases_left,D₂] using base j (de k))
    (fun _=>by simpa only [Hd,joinVectors,Fin.addCases_right,D₂,dot_comm (v (D e))] using part (de k) (dea k)) j
  have Hcover (x : Fin (n+6)→R) (w : ∀ j,dot (W0 j) x=0) (a : ∀ j,dot (E j) x=0) (g : dot (v (D e)) x=0) :
      ∀ j,dot (Hd j) x=0 := Fin.addCases (motive:=fun j=>dot (Hd j) x=0)
    (fun j=>Fin.addCases (motive:=fun j=>dot (Hd (Fin.castAdd 1 j)) x=0)
      (fun j=>by simpa only [Hd,H₁,joinVectors,Fin.addCases_left] using w j)
      (fun j=>by simpa only [Hd,H₁,joinVectors,Fin.addCases_left,Fin.addCases_right] using a j) j)
    (fun _=>by simpa only [Hd,joinVectors,Fin.addCases_right] using g)
  have facts j := simplex_family_compact_polar_geometry_six (fun i=>a i+1) W W0 WL Z o good A ag aa F fg fi fa
    s K H Q S G fr ω v az l lp lz pick (D j) (dg j) (dz j) (da j) (df j) id (fun t=>Nat.lt_succ_self t) pk y yL iw iv
  obtain ⟨LW,LE,_,_,_⟩ := facts e
  have hpD k j : dot (D₂ k) (pk (ix j)).val≤0 := by
    simpa only [D₂,Fin.addCases_left] using (facts (de k)).2.2.1 (Fin.castAdd f (ix j))
  have yD k j : dot (D₂ k) (y j)≤0 := by
    simpa only [D₂,Fin.addCases_right] using (facts (de k)).2.2.1 (Fin.natAdd 3 j)
  have xH t j : dot (Hd t) (pk (ix j)).val=0 := Hcover _
    (fun i=>by simpa only [Fin.addCases_left] using LW i (Fin.castAdd f (ix j)))
    (fun i=>by simpa only [Fin.addCases_left,E] using LE i (Fin.castAdd f (ix j)))
    (mp _ (omitFamilyIndex_not i j)) t
  have yH t j : dot (Hd t) (y j)=0 := Hcover _
    (fun i=>by simpa only [Fin.addCases_right] using LW i (Fin.natAdd 3 j))
    (fun i=>by simpa only [Fin.addCases_right,E] using LE i (Fin.natAdd 3 j))
    (fp j) t
  have nrm (x : Fin (n+6)→R) (nw : ∀ j,dot (W0 j) x=0) (na : ∀ j : Fin (a i),dot (v (A i j.succ)) x=0)
      (nd : dot (v (D e)) x=0) (nb : ∀ j k,dot (v (A (ix j) k)) x=0) : ∀ j,dot (Hd j) x=0 := by
    apply Hcover x nw ?_ nd
    intro j
    change dot (v (A (pick j).1 (pick j).2)) x=0
    rcases omitFamilyIndex_covers i (pick j).1 with h|⟨k,h⟩
    · generalize (pick j).2=u
      revert u
      rw [h]
      intro u
      refine Fin.cases ?_ na u
      have L := congrArg (dot x) (lz i)
      rw [AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.dot_zero_right,AwgnFieldProjection.finSum_succ] at L
      have eq : (fun j : Fin (a i)=>l i j.succ*dot x (v (A i j.succ)))=(fun _=>0) := by
        funext j;rw [dot_comm x,na,AwgnFieldToolkit.mul_zero]
      rw [eq,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero] at L
      have I := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show l i 0≠0 by have p:=lp i 0;grind only)
      have U := congrArg (fun z:R=>z*(1/l i 0)) L
      rw [dot_comm]
      grind only
    · generalize (pick j).2=r
      revert r
      rw [h]
      exact nb k
  obtain ⟨ra⟩ := ready i iz
  exact three_simplexes_first_singleton_polar_six (fun j=>a (ix j)) W W0 WL Z o good s K H Q S G K0 sp fr
    (A i) (ag i) (ai i) (fun j=>A (ix j)) (fun j=>ag (ix j)) (fun j=>ai (ix j))
    (fun j=>aa _ _ (omitFamilyIndex_not i j)) (fun j k ne=>aa _ _ (fun eq=>ne (ixI eq)))
    (D e) (dg e) (da e i) (fun j=>da e (ix j)) v ω (dz e) (fun j=>az (ix j)) (az i) (l i) (lp i) (lz i) ep (ta i) (fun j=>ED i j.succ e)
    (pk i) iz ra c cp ce (fun j=>pk (ix j)) (fun j=>l (ix j)) (fun j=>lp (ix j)) (fun j=>lz (ix j))
    F fg fi (fun j=>fa j i) (fun j k=>fa j (ix k)) (fun j=>Ne.symm (df e j)) y yL Hd HI
    (fun j=>D (de j)) (fun j=>dg (de j)) (fun j=>dz (de j))
    (fun j=>da (de j) i) (fun j e=>dea j (di e)) (fun r j=>da (de r) (ix j)) (fun r=>df (de r))
    (fun j=>ta (ix j)) (fun j u r=>ED (ix j) u.succ (de r)) (fun j u r=>ED (ix j) u (de r)) (fun j=>ready (ix j))
    (fun j u=>ED i j (de u)) (fun j u=>ED i j.succ (de u)) (fun u=>(dot_comm _ _).trans (part (de u) (dea u)))
    di₂ (fun _ _ eq=>deI (di eq)) HDo
    (fun j k ne=>Dn _ _ (fun e=>ne (deI e))) xH yH hpD yD nrm iw iv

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
