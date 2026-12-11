import AWGNSimplexFamilyCompactPairGeometry
import AWGNIndependentDivergentTargetCast

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem one_bounded_simplex_drop_regular_guardsSevenResidual {m n f a b d : Nat} (size : a+d+b=7)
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
    (EI : CoordinateIndependent (fun i : Fin a=>v (A i.succ))) (DI : CoordinateIndependent (fun i=>v (D i)))
    (eD : ∀ i j,dot (v (A i)) (v (D j))=0)
    (off : ∀ i j,i≠j→dot (v (D i)) (v (D j))≤0)
    (pk : SimplexCompactCovering W W0 Z o good A s K S v id) (pp : 0<pk.weight)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    HasTargetDotEdges ((1+f)-d) (fun t=>Fin.addCases (m:=1)
      (fun _=>coordinates (fun i=>Z t (A i)) (pk.α t)) (fun i=>Z t (F i))) := by
  let inv := fun t B=>compactSiteWeight (fun _ : Fin 1=>Z t B) 0
  let e := fun i : Fin a=>v (A i.succ)
  let head := joinVectors W0 e
  let V := fun i=>v (D i)
  let U := fun t=>coordinates (fun j=>Z t (A j)) (pk.α t)
  let P := fun t=>orthogonalResidual (fun i=>W t (pk.p i)) (pk.h t) (U t)
  let M : Nat→Fin (1+f)→Fin (n+7)→R := fun t=>Fin.addCases (fun _ : Fin 1=>U t) (fun i=>Z t (F i))
  let N : Nat→Fin (1+f)→Fin (n+7)→R := fun t=>Fin.addCases (fun _ : Fin 1=>P t) (fun i=>Z t (F i))
  let L : Fin (1+f)→Fin (n+7)→R := Fin.addCases (fun _ : Fin 1=>pk.val) y
  let w : Nat→Fin (1+f)→R := fun t=>Fin.addCases
    (fun _ : Fin 1=>compactSiteWeight (fun _ : Fin 1=>P t) 0) (fun _=>1)
  let Ω : Fin (1+f)→R := Fin.addCases (fun _ : Fin 1=>pk.weight) (fun _=>1)
  let A' := fun (_ : Fin 1)=>A
  let pick := fun i : Fin a=>(⟨0,i.succ⟩ : Sigma (fun _ : Fin 1=>Fin (a+1)))
  obtain ⟨LW,LE,_mass,rel⟩ := simplex_family_compact_pair_geometry (fun _ : Fin 1=>a+1) W W0 WL Z o good
    A' (fun _=>ag) (fun i j h=>False.elim (h (Subsingleton.elim _ _))) F fg fi (fun i _=>fa i)
    s K H Q S G fr ω v (fun _=>az) (fun _=>l) (fun _=>lp) (fun _=>lz) pick id
    (fun t=>Nat.lt_succ_self t) (fun _=>pk) y yl iw iv
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have norm D (dg : good D) i : dot (W0 i) (v D)=0 :=
    geom.2.1 _ dg _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (iv _ dg) i
  have HI : CoordinateIndependent head :=
    AwgnFieldProjection.independent_orthogonal_join W0 e geom.1 EI (fun i j=>norm _ (ag j.succ) i)
  have bn i j : dot (head i) (V j)=0 := Fin.addCases (motive:=fun i=>dot (head i) (V j)=0)
    (fun k=>by simpa only [head,joinVectors,Fin.addCases_left] using norm _ (dg j) k)
    (fun k=>by simpa only [head,e,joinVectors,Fin.addCases_right] using eD k.succ j) i
  have an i j : dot (head i) (L j)=0 := Fin.addCases (motive:=fun i=>dot (head i) (L j)=0)
    (fun k=>by simpa only [head,joinVectors,Fin.addCases_left] using LW k j)
    (fun k=>by simpa only [head,e,joinVectors,Fin.addCases_right,A',pick] using LE k j) i
  have wp t i : 0<w t i := Fin.addCases (motive:=fun i=>0<w t i)
    (fun _=>by simpa only [w,Fin.addCases_left] using compact_weight_positive (fun _ : Fin 1=>P t) 0)
    (fun _=>by simp only [w,Fin.addCases_right];grind only) i
  have op i : 0<Ω i := Fin.addCases (motive:=fun i=>0<Ω i)
    (fun _=>by simpa only [Ω,Fin.addCases_left] using pp)
    (fun _=>by simp only [Ω,Fin.addCases_right];grind only) i
  have wl i : RealConverges (fun t=>w t i) (Ω i) := Fin.addCases (motive:=fun i=>RealConverges (fun t=>w t i) (Ω i))
    (fun _=>by simpa only [w,Ω,Fin.addCases_left,id] using pk.weightL)
    (fun _=>by simpa only [w,Ω,Fin.addCases_right] using limit_const (1:R)) i
  have al i j : RealConverges (fun t=>w t i*N t i j) (L i j) :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>w t i*N t i j) (L i j))
      (fun _=>by simpa only [w,N,L,Fin.addCases_left,id] using pk.valL j)
      (fun i=>by simpa only [w,N,L,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using yl i j) i
  have relD i j : ∃ u : Nat→R,RelativeScoreTail u (fun t=>dot (Z t (D i)) (N t j)) K := by
    refine Fin.addCases (motive:=fun j=>∃ u : Nat→R,RelativeScoreTail u (fun t=>dot (Z t (D i)) (N t j)) K) ?_ ?_ j
    · intro j
      exact ⟨(fun t=>dot (Z t (D i)) (U t)),by
        simp only [N,Fin.addCases_left]
        exact relative_score_tail_swap_dot _ _ _ _ K (covering_simplex_external_relative pk _ (dg i) (da i))⟩
    · intro j
      refine ⟨(fun t=>dot (Z t (D i)) (Z t (F j))),?_⟩
      simp only [N,Fin.addCases_right]
      exact ⟨(fun t=>fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (dg i) (fg j) (df i j)),
        (fun _=>0),(fun _=>0),(fun _=>AwgnFieldToolkit.le_refl),(fun _=>AwgnFieldToolkit.le_refl),
        limit_const 0,limit_const 0,(fun t=>by unfold realAbs;split <;> grind only)⟩
  exact bounded_compact_drop_with_head_cast (n:=n+a) (d:=d) (h:=b) (by omega) head HI M N
    (fun t i=>Z t (D i)) L V w (fun t i=>inv t (D i)) Ω K (fun t i=>le_of_lt (wp t i))
    (fun _ _=>le_of_lt (compact_weight_positive _ _)) op wl
    (fun i=>by simpa only [dz] using iw _ (dg i)) al (fun i=>iv _ (dg i)) an bn DI off
    (fun i j h=>by simpa only [M,N,A',id] using rel i j h) relD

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
