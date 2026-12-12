import AWGNSimplexFamilyCompactPairGeometry
import AWGNMixedCompactIndependentDrop

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem simplex_family_drop_independent_compact_profilesSevenResidual {m n f a b d q : Nat} (size : a+d+b=7)
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (arity : Fin q→Nat)
    (A : (i : Fin q)→Fin (arity i)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (aa : ∀ i j,i≠j→∀ u v,A i u≠A j v)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j k,F i≠A j k)
    (D : Fin b→CentroidBlock m) (dg : ∀ i,good (D i))
    (da : ∀ i j k,D i≠A j k) (df : ∀ i j,D i≠F j)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (az : ∀ i j,ω (A i j)=0) (dz : ∀ i,ω (D i)=0)
    (l : (i : Fin q)→Fin (arity i)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (pick : Fin a→Sigma (fun i : Fin q=>Fin (arity i)))
    (EI : CoordinateIndependent (fun k=>v (A (pick k).1 (pick k).2)))
    (eD : ∀ i j k,dot (v (A i j)) (v (D k))=0)
    (off : ∀ i j,i≠j→dot (v (D i)) (v (D j))≤0)
    (pk : ∀ i,SimplexCompactCovering W W0 Z o good (A i) s K S v id)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (ind : ∀ z (E : Fin z→Fin q),Function.Injective E→(∀ i,(pk (E i)).weight=0)→
      CoordinateIndependent (joinVectors (fun i=>v (D i)) (fun i=>(pk (E i)).val))) :
    HasTargetDotEdges ((q+f)-d) (fun t=>Fin.addCases (m:=q)
      (fun i=>coordinates (fun j=>Z t (A i j)) ((pk i).α t)) (fun i=>Z t (F i))) := by
  let inv := fun t B=>compactSiteWeight (fun _ : Fin 1=>Z t B) 0
  let e := fun i : Fin a=>v (A (pick i).1 (pick i).2)
  let head := joinVectors W0 e
  let V := fun i=>v (D i)
  let U := fun t i=>coordinates (fun j=>Z t (A i j)) ((pk i).α t)
  let P := fun t i=>orthogonalResidual (fun j=>W t ((pk i).p j)) ((pk i).h t) (U t i)
  let M : Nat→Fin (q+f)→Fin (n+7)→R := fun t=>Fin.addCases (U t) (fun i=>Z t (F i))
  let N : Nat→Fin (q+f)→Fin (n+7)→R := fun t=>Fin.addCases (P t) (fun i=>Z t (F i))
  let L : Fin (q+f)→Fin (n+7)→R := Fin.addCases (fun i=>(pk i).val) y
  let w : Nat→Fin (q+f)→R := fun t=>Fin.addCases
    (fun i=>compactSiteWeight (fun _ : Fin 1=>P t i) 0) (fun _=>1)
  let Ω : Fin (q+f)→R := Fin.addCases (fun i=>(pk i).weight) (fun _=>1)
  obtain ⟨LW,LE,_mass,rel⟩ := simplex_family_compact_pair_geometry arity W W0 WL Z o good
    A ag aa F fg fi fa s K H Q S G fr ω v az l lp lz pick id (fun t=>Nat.lt_succ_self t) pk y yl iw iv
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have norm D (dg : good D) i : dot (W0 i) (v D)=0 :=
    geom.2.1 _ dg _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (iv _ dg) i
  have HI : CoordinateIndependent head :=
    AwgnFieldProjection.independent_orthogonal_join W0 e geom.1 EI (fun i j=>norm _ (ag (pick j).1 (pick j).2) i)
  have bn i j : dot (head i) (V j)=0 := Fin.addCases (motive:=fun i=>dot (head i) (V j)=0)
    (fun k=>by simpa only [head,joinVectors,Fin.addCases_left] using norm _ (dg j) k)
    (fun k=>by simpa only [head,e,joinVectors,Fin.addCases_right] using eD (pick k).1 (pick k).2 j) i
  have an i j : dot (head i) (L j)=0 := Fin.addCases (motive:=fun i=>dot (head i) (L j)=0)
    (fun k=>by simpa only [head,joinVectors,Fin.addCases_left] using LW k j)
    (fun k=>by simpa only [head,e,joinVectors,Fin.addCases_right] using LE k j) i
  have wp t i : 0<w t i := Fin.addCases (motive:=fun i=>0<w t i)
    (fun i=>by simpa only [w,Fin.addCases_left] using compact_weight_positive (fun _ : Fin 1=>P t i) 0)
    (fun _=>by simp only [w,Fin.addCases_right];grind only) i
  have op i : 0≤Ω i := Fin.addCases (motive:=fun i=>0≤Ω i)
    (fun i=>by simpa only [Ω,Fin.addCases_left] using (pk i).weight0)
    (fun _=>by simp only [Ω,Fin.addCases_right];grind only) i
  have wl i : RealConverges (fun t=>w t i) (Ω i) := Fin.addCases (motive:=fun i=>RealConverges (fun t=>w t i) (Ω i))
    (fun i=>by simpa only [w,Ω,Fin.addCases_left,id] using (pk i).weightL)
    (fun _=>by simpa only [w,Ω,Fin.addCases_right] using limit_const (1:R)) i
  have al i j : RealConverges (fun t=>w t i*N t i j) (L i j) :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>w t i*N t i j) (L i j))
      (fun i=>by simpa only [w,N,L,Fin.addCases_left,id] using (pk i).valL j)
      (fun i=>by simpa only [w,N,L,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using yl i j) i
  have relD i j : ∃ u : Nat→R,RelativeScoreTail u (fun t=>dot (Z t (D i)) (N t j)) K := by
    refine Fin.addCases (motive:=fun j=>∃ u : Nat→R,RelativeScoreTail u (fun t=>dot (Z t (D i)) (N t j)) K) ?_ ?_ j
    · intro j
      exact ⟨(fun t=>dot (Z t (D i)) (U t j)),by
        simp only [N,Fin.addCases_left]
        exact relative_score_tail_swap_dot _ _ _ _ K (covering_simplex_external_relative (pk j) _ (dg i) (da i j))⟩
    · intro j
      refine ⟨(fun t=>dot (Z t (D i)) (Z t (F j))),?_⟩
      simp only [N,Fin.addCases_right]
      exact ⟨(fun t=>fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (dg i) (fg j) (df i j)),
        (fun _=>0),(fun _=>0),(fun _=>AwgnFieldToolkit.le_refl),(fun _=>AwgnFieldToolkit.le_refl),
        limit_const 0,limit_const 0,(fun t=>by unfold realAbs;split <;> grind only)⟩
  have pol i j : dot (V i) (L j)≤0 := by
    obtain ⟨u,H⟩ := relD i j
    exact normalized_relative_pair_score_nonpositive u (fun t=>Z t (D i)) (fun t=>N t j)
      (fun t=>inv t (D i)) (fun t=>w t j) K 0 (Ω j) (V i) (L j) H
      (fun t=>le_of_lt (compact_weight_positive _ _)) (fun t=>le_of_lt (wp t j))
      (by simpa only [dz] using iw _ (dg i)) (wl j) (by rw [AwgnFieldToolkit.zero_mul])
      (fun k=>iv _ (dg i) k) (al j)
  apply mixed_compact_target_of_independent_zero_profiles (n:=n+a) (d:=d) (g:=b) (by omega) head HI M N L V w Ω K
    (fun t i=>le_of_lt (wp t i)) op wl al an bn off pol
    (fun i j h=>by simpa only [M,N,id] using rel i j h)
  intro z E Ei ez
  have bnd i : (E i).val<q := by
    have P := ez i
    have H : ∀ j : Fin (q+f), Ω j=0→j.val<q := by
      intro j
      refine Fin.addCases (motive:=fun j=>Ω j=0→j.val<q) ?_ ?_ j
      · intro k _
        exact k.isLt
      · intro k h
        have bad : (1:R)=0 := by simpa only [Ω,Fin.addCases_right] using h
        grind only
    exact H _ P
  let e := fun (i : Fin z)=> (⟨(E i).val,bnd i⟩ : Fin q)
  have eq i : Fin.castAdd f (e i)=E i := Fin.ext rfl
  have ei : Function.Injective e := fun i j h=>Ei (by rw [←eq i,←eq j,h])
  have ez' i : (pk (e i)).weight=0 := by
    have H := ez i
    rw [←eq i] at H
    simpa only [Ω,Fin.addCases_left] using H
  have E' : (fun i=>L (E i))=(fun i=>(pk (e i)).val) := by
    funext i
    rw [←eq i]; simp only [L,Fin.addCases_left]
  rw [E']
  exact ind z e ei ez'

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
