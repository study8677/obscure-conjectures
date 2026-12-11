import AWGNTwoPairsTwoRegularCompactPolar
import AWGNEighthRegularSpanningSelector
import AWGNTwoNegativeConeDisjointSupports

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 21000000 in
theorem two_pairs_two_regular_compact_cone {m n f : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→Fin 2→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fd : ∀ i j k,F i≠A j k)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+4)→R)
    (az : ∀ i j,ω (A i j)=0)
    (l : Fin 2→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (D : Fin 2→CentroidBlock m) (dg : ∀ k,good (D k)) (dz : ∀ k,ω (D k)=0)
    (da : ∀ k i j,D k≠A i j) (df : ∀ k i,D k≠F i)
    (τ : Nat→Nat) (ts : StrictSteps τ)
    (pk : ∀ i,PairCoveringCompactOnFour W W0 Z o good (A i) s K S v τ)
    (y : Fin f→Fin (n+4)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (ei : CoordinateIndependent (fun i=>v (A i 0)))
    (di : CoordinateIndependent (fun j=>v (D j)))
    (ad : ∀ i j,dot (v (A i 0)) (v (D j))=0)
    (DP : ∀ i,0<dot (v (D i)) (v (D i)))
    (off : ∀ i j,i≠j→dot (v (D i)) (v (D j))≤0)
    :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ c : Fin 2→Fin 2→R,
      (∀ i j,0≤c i j) ∧ (∀ i,(pk i).val=(fun j=> -(coordinates (fun k=>v (D k)) (c i) j))) ∧
      (∀ i j k,c i j=0→0<c i k→dot (v (D j)) (v (D k))=0) ∧
      (∀ i,(pk i).weight=0→0<dot (pk i).val (pk i).val) ∧
      (∀ i j,i≠j→(pk i).weight=0→dot (pk i).val (pk j).val≤0) ∧
      (∀ i j,(pk i).weight=0→dot (pk i).val (y j)≤0) ∧
      (∀ i j,(pk i).weight=0→0<c i j→(∀ a,a≠i→dot (v (D j)) (pk a).val=0)
        ∧ (∀ a,dot (v (D j)) (y a)=0)) ∧
      ((∀ i,(pk i).weight=0) →
        ∃ i j : Fin 2,i≠j ∧ 0<c 0 i ∧ c 1 i=0 ∧ 0<c 1 j ∧ c 0 j=0 ∧ dot (v (D i)) (v (D j))=0
          ∧ (∀ b,y b=(fun _=>0))) := by
  classical
  intro inv wl vl
  let U := fun t i=>coordinates (fun j=>Z (τ t) (A i j)) ((pk i).α t)
  let P := fun t i=>orthogonalResidual (fun j=>W (τ t) ((pk i).p j)) ((pk i).h t) (U t i)
  let q := fun t i=>compactSiteWeight (fun _ : Fin 1=>P t i) 0
  obtain ⟨zW,zE,polD,DR,Rel⟩ :=
    two_pairs_two_regular_compact_polar_geometry W W0 WL Z o good A ag dis F fg fi fd s K H Q S G fr ω v az l lp lz
      D dg dz da df τ ts pk y yL wl vl
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have EW i j : dot (W0 i) (v (A j 0))=0 := geom.2.1 _ (ag j 0) _ (fun t=>inv t (A j 0))
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (vl _ (ag j 0)) i
  let Head : Fin (n+2)→Fin (n+4)→R := joinVectors W0 (fun i=>v (A i 0))
  have HI : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 ei EW
  have Vn i j : dot (Head i) (v (D j))=0 :=
    Fin.addCases (motive:=fun i=>dot (Head i) (v (D j))=0)
      (fun i=>by simpa only [Head,joinVectors,Fin.addCases_left] using DR j i)
      (fun i=>by simpa only [Head,joinVectors,Fin.addCases_right] using ad i j) i
  have pW i j : dot (W0 j) (pk i).val=0 := by
    simpa only [Fin.addCases_left] using zW (Fin.castAdd f i) j
  have pE i j : dot (v (A j 0)) (pk i).val=0 := by
    simpa only [Fin.addCases_left] using zE (Fin.castAdd f i) j
  have pD j i : dot (v (D j)) (pk i).val≤0 := by
    simpa only [Fin.addCases_left] using polD j (Fin.castAdd f i)
  have fD j i : dot (v (D j)) (y i)≤0 := by
    simpa only [Fin.addCases_right] using polD j (Fin.natAdd 2 i)
  have cex i := ambient_full_polar_negative_cone (d:=2) Head HI (fun k=>v (D k)) di Vn off (pk i).val
    (fun j=>Fin.addCases (motive:=fun j=>dot (Head j) (pk i).val=0)
      (fun k=>by simpa only [Head,joinVectors,Fin.addCases_left] using pW i k)
      (fun k=>by simpa only [Head,joinVectors,Fin.addCases_right] using pE i k) j) (fun j=>pD j i)
  let c := fun i=>Classical.choose (cex i)
  have c0 i j := (Classical.choose_spec (cex i)).1 j
  have cE i := (Classical.choose_spec (cex i)).2.1
  have sep i := (Classical.choose_spec (cex i)).2.2
  have pos i (zero : (pk i).weight=0) : 0<dot (pk i).val (pk i).val := by
    apply centroid_heavy_self_positive
    have M := (pk i).mass
    rwa [zero,AwgnFieldToolkit.zero_add] at M
  have norm i j (ne : i≠j) (zero : (pk i).weight=0) : dot (pk i).val (pk j).val≤0 := by
    have E := Rel (Fin.castAdd f i) (Fin.castAdd f j)
      (fun h=>ne (Fin.ext (congrArg (fun i : Fin (2+f)=>i.val) h)))
    simp only [Fin.addCases_left] at E
    exact normalized_relative_pair_score_nonpositive (fun t=>dot (U t i) (U t j))
      (fun t=>P t i) (fun t=>P t j) (fun t=>q t i) (fun t=>q t j) K
      (pk i).weight (pk j).weight (pk i).val (pk j).val E
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (pk i).weightL (pk j).weightL (by rw [zero,AwgnFieldToolkit.zero_mul])
      (pk i).valL (pk j).valL
  have normF i j (zero : (pk i).weight=0) : dot (pk i).val (y j)≤0 := by
    have ni : Fin.castAdd f i≠Fin.natAdd 2 j := by
      intro H
      have C := congrArg (fun i : Fin (2+f)=>i.val) H
      change i.val=2+j.val at C
      omega
    have E := Rel _ _ ni
    simp only [Fin.addCases_left,Fin.addCases_right] at E
    exact normalized_relative_pair_score_nonpositive (fun t=>dot (U t i) (Z (τ t) (F j)))
      (fun t=>P t i) (fun t=>Z (τ t) (F j)) (fun t=>q t i) (fun _=>1) K
      (pk i).weight 1 (pk i).val (y j) E
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
      (pk i).weightL (limit_const 1) (by rw [zero,AwgnFieldToolkit.zero_mul]) (pk i).valL
      (fun k=>by simpa only [Lean.Grind.Semiring.one_mul] using limit_along_strict_steps _ _ (yL j k) τ ts)
  have kill i j (hp : 0<c i j) (u : Fin (n+4)→R) (pol : ∀ k,dot (v (D k)) u≤0)
      (cap : dot (pk i).val u≤0) : dot (v (D j)) u=0 := by
    let a := fun k=> -(c i k*dot (v (D k)) u)
    have a0 k : 0≤a k := by
      have J := AwgnFieldToolkit.mul_nonneg (c0 i k) (show 0≤ -(dot (v (D k)) u) by have H:=pol k;grind only)
      dsimp [a];grind only
    have S : finSum a=dot (pk i).val u := by
      rw [cE i,show (fun j=> -(coordinates (fun k=>v (D k)) (c i) j))=
        (fun j=>(-1:R)*coordinates (fun k=>v (D k)) (c i) j) by funext j;grind only,dot_scale_left_real,dot_comm _ u,
        AwgnFieldProjection.dot_coordinates]
      rw [←AwgnFieldProjection.finSum_scale]
      congr 1
      funext k
      dsimp [a]
      rw [dot_comm u]
      grind only
    have entry := finite_sum_entry_le a a0 j
    rw [S] at entry
    by_cases E : dot (v (D j)) u=0
    · exact E
    · have H := AwgnFieldToolkit.mul_pos hp (show 0< -(dot (v (D j)) u) by have t:=pol j;grind only)
      dsimp [a] at entry
      grind only
  have orth i j (zero : (pk i).weight=0) (hp : 0<c i j) :
      (∀ a,a≠i→dot (v (D j)) (pk a).val=0) ∧ (∀ a,dot (v (D j)) (y a)=0) :=
    ⟨fun a N=>kill i j hp _ (fun k=>pD k a) (norm i a (Ne.symm N) zero),
     fun a=>kill i j hp _ (fun k=>fD k a) (normF i a zero)⟩
  refine ⟨c,c0,cE,sep,pos,norm,normF,orth,?_⟩
  intro z
  obtain ⟨i,j,ij,ci,ei,ej,cj,pair⟩ := two_regular_negative_cone_polar_support_disjoint (fun k=>v (D k))
    (c 0) (c 1) (pk 0).val (pk 1).val (c0 0) (c0 1) (cE 0) (cE 1)
    (pos 0 (z 0)) (pos 1 (z 1)) (fun k=>pD k 0) (norm 0 1 (by decide) (z 0)) (sep 1) DP
  refine ⟨i,j,ij,ci,ei,ej,cj,pair,?_⟩
  intro b
  have allD k : dot (v (D k)) (y b)=0 := by
    have E : k=i ∨ k=j := by
      have I := i.isLt
      have J := j.isLt
      have K := k.isLt
      have V : i.val≠j.val := fun h=>ij (Fin.ext h)
      by_cases h : k.val=i.val
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by omega))
    rcases E with rfl|rfl
    · exact (orth 0 k (z 0) ci).2 b
    · exact (orth 1 k (z 1) ej).2 b
  have nW k : dot (W0 k) (y b)=0 := by
    simpa only [Fin.addCases_right] using zW (Fin.natAdd 2 b) k
  have nE k : dot (v (A k 0)) (y b)=0 := by
    simpa only [Fin.addCases_right] using zE (Fin.natAdd 2 b) k
  let J := joinVectors Head (fun i=>v (D i))
  have JI : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ HI di Vn
  have Jo k : dot (y b) (J k)=0 := by
    rw [dot_comm]
    refine Fin.addCases (motive:=fun k=>dot (J k) (y b)=0) ?_ ?_ k
    · intro l
      simp only [J,joinVectors,Fin.addCases_left]
      exact Fin.addCases (motive:=fun k=>dot (Head k) (y b)=0)
        (fun k=>by simpa only [Head,joinVectors,Fin.addCases_left] using nW k)
        (fun k=>by simpa only [Head,joinVectors,Fin.addCases_right] using nE k) l
    · intro l
      simpa only [J,joinVectors,Fin.addCases_right] using allD l
  obtain ⟨u,ue⟩ := AwgnFieldProjection.basis_spans J JI (y b)
  have H := congrArg (dot (y b)) ue
  rw [AwgnFieldProjection.dot_coordinates] at H
  simp only [Jo,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero] at H
  exact funext (AwgnFieldProjection.dot_self_eq_zero _ H.symm)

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
