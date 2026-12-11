import AWGNSimplexFamilyCompactPairGeometry
import AWGNIndependentDivergentTargetCast

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem one_divergent_simplex_drop_independent_regular_joinSevenResidual {m n f a b d : Nat} (size : a+d+(1+b)=7)
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin (a+1)→CentroidBlock m) (ag : ∀ i,good (A i))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j)
    (D : Fin b→CentroidBlock m) (dg : ∀ i,good (D i))
    (da : ∀ i j,D i≠A j) (df : ∀ i j,D i≠F j)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (az : ∀ i,ω (A i)=0) (dz : ∀ i,ω (D i)=0)
    (l : Fin (a+1)→R) (lp : ∀ i,0<l i)
    (lz : coordinates (fun j=>v (A j)) l=(fun _=>0))
    (EI : CoordinateIndependent (fun i : Fin a=>v (A i.succ)))
    (eD : ∀ i j,dot (v (A i)) (v (D j))=0)
    (off : ∀ i j,i≠j→dot (v (D i)) (v (D j))≤0)
    (pk : SimplexCompactCovering W W0 Z o good A s K S v id) (pz : pk.weight=0)
    (joinI : CoordinateIndependent (joinVectors (fun _ : Fin 1=>pk.val) (fun i=>v (D i))))
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    HasTargetDotEdges (f-d) (fun t i=>Z t (F i)) := by
  let inv := fun t B=>compactSiteWeight (fun _ : Fin 1=>Z t B) 0
  let e := fun i : Fin a=>v (A i.succ)
  let head := joinVectors W0 e
  let U := fun t=>coordinates (fun j=>Z t (A j)) (pk.α t)
  let P := fun t=>orthogonalResidual (fun i=>W t (pk.p i)) (pk.h t) (U t)
  let M := fun t i=>Z t (F i)
  let V := joinVectors (fun _ : Fin 1=>pk.val) (fun i=>v (D i))
  let Y := fun t=>joinVectors (fun _ : Fin 1=>P t) (fun i=>Z t (D i))
  let z : Nat→Fin (1+b)→R := fun t=>Fin.addCases
    (fun _ : Fin 1=>compactSiteWeight (fun _ : Fin 1=>P t) 0) (fun i=>inv t (D i))
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have norm D (dg : good D) i : dot (W0 i) (v D)=0 :=
    geom.2.1 _ dg _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (iv _ dg) i
  have HI : CoordinateIndependent head :=
    AwgnFieldProjection.independent_orthogonal_join W0 e geom.1 EI (fun i j=>norm _ (ag j.succ) i)
  have cap := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have yE i j : dot (e i) (y j)=0 := by
    apply positive_dependency_polar_is_orthogonal (fun j=>v (A j)) l lp lz (y j) ?_ i.succ
    intro k
    exact projected_polar_from_diverging_anchor (fun t=>Z t (A k)) (fun t=>Z t (F j))
      (fun t=>inv t (A k)) _ _ K (fun _=>le_of_lt (compact_weight_positive _ _))
      (by simpa only [az] using iw _ (ag k)) (iv _ (ag k)) (yl j)
      (fun t=>cap _ _ _ (ag k) (fg j) (Ne.symm (fa j k)))
  have an i j : dot (head i) (y j)=0 := Fin.addCases (motive:=fun i=>dot (head i) (y j)=0)
    (fun k=>by simpa only [head,joinVectors,Fin.addCases_left] using geom.2.2 _ (fg j) _ (yl j) k)
    (fun k=>by simpa only [head,joinVectors,Fin.addCases_right] using yE k j) i
  have bn i j : dot (head i) (V j)=0 := Fin.addCases (motive:=fun j=>dot (head i) (V j)=0)
    (fun _=>by
      simp only [V,joinVectors,Fin.addCases_left]
      exact Fin.addCases (motive:=fun i=>dot (head i) pk.val=0)
        (fun k=>by simpa only [head,joinVectors,Fin.addCases_left] using pk.Wval k)
        (fun k=>by simpa only [head,e,joinVectors,Fin.addCases_right] using pk.Aval k.succ) i)
    (fun j=>by
      simp only [V,joinVectors,Fin.addCases_right]
      exact Fin.addCases (motive:=fun i=>dot (head i) (v (D j))=0)
        (fun k=>by simpa only [head,joinVectors,Fin.addCases_left] using norm _ (dg j) k)
        (fun k=>by simpa only [head,e,joinVectors,Fin.addCases_right] using eD k.succ j) i) j
  have rel i : RelativeScoreTail (fun t=>dot (U t) (Z t (D i))) (fun t=>dot (P t) (Z t (D i))) K :=
    covering_simplex_external_relative pk _ (dg i) (da i)
  have pol i : dot pk.val (v (D i))≤0 := normalized_relative_pair_score_nonpositive _ P (fun t=>Z t (D i))
    (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0) (fun t=>inv t (D i)) K 0 0 pk.val (v (D i))
    (rel i) (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
    (by simpa only [pz,id] using pk.weightL) (by simpa only [dz] using iw _ (dg i))
    (by rw [AwgnFieldToolkit.mul_zero]) (pk.valL) (iv _ (dg i))
  have cross i j : i≠j→dot (V i) (V j)≤0 := by
    refine Fin.addCases (motive:=fun i=>i≠j→dot (V i) (V j)≤0) ?_ ?_ i
    · intro i
      refine Fin.addCases (motive:=fun j=>Fin.castAdd b i≠j→dot (V (Fin.castAdd b i)) (V j)≤0) ?_ ?_ j
      · intro k h;exact False.elim (h (congrArg (Fin.castAdd b) (Subsingleton.elim _ _)))
      · intro k _;simpa only [V,joinVectors,Fin.addCases_left,Fin.addCases_right] using pol k
    · intro i
      refine Fin.addCases (motive:=fun j=>Fin.natAdd 1 i≠j→dot (V (Fin.natAdd 1 i)) (V j)≤0) ?_ ?_ j
      · intro k _;simpa only [V,joinVectors,Fin.addCases_left,Fin.addCases_right,dot_comm (v (D i)) pk.val] using pol i
      · intro k h
        simpa only [V,joinVectors,Fin.addCases_right] using off i k (fun e=>h (congrArg (Fin.natAdd 1) e))
  have z0 t i : 0≤z t i := Fin.addCases (motive:=fun i=>0≤z t i)
    (fun _=>by simpa only [z,Fin.addCases_left] using le_of_lt (compact_weight_positive (fun _ : Fin 1=>P t) 0))
    (fun k=>by simpa only [z,Fin.addCases_right,inv] using le_of_lt (compact_weight_positive (fun _ : Fin 1=>Z t (D k)) 0)) i
  have zl i : RealConverges (fun t=>z t i) 0 := Fin.addCases (motive:=fun i=>RealConverges (fun t=>z t i) 0)
    (fun _=>by simpa only [z,Fin.addCases_left,pz,id] using pk.weightL)
    (fun k=>by simpa only [z,Fin.addCases_right,dz] using iw _ (dg k)) i
  have bl i j : RealConverges (fun t=>z t i*Y t i j) (V i j) := Fin.addCases (motive:=fun i=>RealConverges (fun t=>z t i*Y t i j) (V i j))
    (fun _=>by simpa only [z,Y,V,joinVectors,Fin.addCases_left,id] using pk.valL j)
    (fun k=>by simpa only [z,Y,V,joinVectors,Fin.addCases_right] using iv _ (dg k) j) i
  have refl {u : Nat→R} (H : ∀ t,u t≤K) : RelativeScoreTail u u K :=
    ⟨H,(fun _=>0),(fun _=>0),(fun _=>AwgnFieldToolkit.le_refl),(fun _=>AwgnFieldToolkit.le_refl),
      limit_const 0,limit_const 0,(fun t=>by unfold realAbs;split <;> grind only)⟩
  have rd i j : ∃ u : Nat→R,RelativeScoreTail u (fun t=>dot (Y t i) (M t j)) K := Fin.addCases
    (motive:=fun i=>∃ u : Nat→R,RelativeScoreTail u (fun t=>dot (Y t i) (M t j)) K)
    (fun _=>⟨(fun t=>dot (U t) (Z t (F j))),by
      simpa only [Y,joinVectors,Fin.addCases_left,M,U,P,id] using covering_simplex_external_relative pk _ (fg j) (fa j)⟩)
    (fun k=>⟨(fun t=>dot (Z t (D k)) (Z t (F j))),by
      simpa only [Y,joinVectors,Fin.addCases_right,M] using refl (fun t=>cap t _ _ (dg k) (fg j) (df k j))⟩) i
  exact bounded_compact_drop_with_head_cast (n:=n+a) (d:=d) (h:=1+b) (by omega) head HI M M Y y V
    (fun _ _=>1) z (fun _=>1) K (fun _ _=>by grind only) z0 (fun _=>by grind only) (fun _=>limit_const 1)
    zl (fun i j=>by simpa only [M,Lean.Grind.Semiring.one_mul] using yl i j) bl an bn joinI cross
    (fun i j ne=>refl (fun t=>cap t _ _ (fg i) (fg j) (fun h=>ne (fi h)))) rd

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
