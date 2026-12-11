import AWGNDualCenteredPhysicalSimplexMergeFive
import AWGNIndependentOrthogonalCons
import AWGNTenthFullSupportClosed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

theorem three_distinct_fin_three_cover (a b c j : Fin 3)
    (ab : a≠b) (ca : c≠a) (cb : c≠b) : j=a ∨ j=b ∨ j=c := by
  have h : ∀ a b c j : Fin 3,a≠b→c≠a→c≠b→j=a ∨ j=b ∨ j=c := by decide
  exact h a b c j ab ca cb

theorem third_fin_three_exists (a b : Fin 3) (ab : a≠b) : ∃ c : Fin 3,c≠a ∧ c≠b := by
  obtain ⟨j,hj⟩ := (spare_two_of_three_covers a b).resolve_left (Ne.symm ab)
  refine ⟨spare_two_of_three a (other_polar_label j),spare_two_of_three_avoids a _,?_⟩
  intro h
  exact other_polar_label_ne j (spare_two_of_three_injective a _ _ (h.trans hj))

theorem fin_join_injective_disjoint {a b : Nat} {X : Type}
    (A : Fin a→X) (B : Fin b→X) (ai : Function.Injective A) (bi : Function.Injective B)
    (ab : ∀ i j,A i≠B j) : Function.Injective (Fin.addCases (motive:=fun _=>X) A B) := by
  intro i j
  let M := Fin.addCases (motive:=fun _=>X) A B
  refine Fin.addCases (motive:=fun i=>M i=M j→i=j) ?_ ?_ i
  · intro i
    refine Fin.addCases (motive:=fun j=>M (Fin.castAdd b i)=M j→Fin.castAdd b i=j) ?_ ?_ j
    · intro j h
      exact congrArg (Fin.castAdd b) (ai (by simpa only [M,Fin.addCases_left] using h))
    · intro j h
      exact False.elim (ab i j (by simpa only [M,Fin.addCases_left,Fin.addCases_right] using h))
  · intro i
    refine Fin.addCases (motive:=fun j=>M (Fin.natAdd a i)=M j→Fin.natAdd a i=j) ?_ ?_ j
    · intro j h
      exact False.elim (ab j i (by simpa only [M,Fin.addCases_left,Fin.addCases_right] using h.symm))
    · intro j h
      exact congrArg (Fin.natAdd a) (bi (by simpa only [M,Fin.addCases_right] using h))

set_option maxHeartbeats 11000000 in
theorem three_simplex_rank_one_double_closed_five {m n f : Nat}
    (ar : Fin 3→Nat)
    (W : Nat→Fin n→Fin (n+5)→R) (W0 : Fin n→Fin (n+5)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+5)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : (i : Fin 3)→Fin (ar i+1)→CentroidBlock m)
    (ag : ∀ i j,good (A i j)) (ai : ∀ i,Function.Injective (A i))
    (dis : ∀ i j,i≠j→∀ x y,A i x≠A j y)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i))
    (fd : ∀ i j l,F i≠A j l)
    (F0 : ∀ i j,RealConverges (fun t=>Z t (F i) j) 0)
    (v : CentroidBlock m→Fin (n+5)→R) (ω : CentroidBlock m→R) (az : ∀ i j,ω (A i j)=0)
    (l : (i : Fin 3)→Fin (ar i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (pk : ∀ i,SimplexCompactCovering W W0 Z o good (A i) s K S v id)
    (ready : ∀ i,(pk i).weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o good (A i) s K H Q S G fr v (pk i)))
    (x : Fin (n+5)→R) (xp : 0<dot x x) (c : Fin 3→R)
    (u w : Fin 3) (uw : u≠w) (uz : (pk u).weight=0) (wz : (pk w).weight=0)
    (neg : c u*c w<0) (vals : ∀ i j,(pk i).val j=c i*x j)
    (oth : ∀ i,i≠u→i≠w→0<(pk i).weight ∧ ∀ j,(pk i).val j=0)
    (ti : ∀ i,CoordinateIndependent (fun j : Fin (ar i)=>v (A i j.succ)))
    (to : ∀ i j,i≠j→∀ (a : Fin (ar i)) (b : Fin (ar j)),dot (v (A i a.succ)) (v (A j b.succ))=0)
    (xo : ∀ i (j : Fin (ar i)),dot x (v (A i j.succ))=0)
    (span : ∀ y : Fin (n+5)→R,(∀ i,dot (W0 i) y=0) →
      (∀ i (j : Fin (ar i)),dot (v (A i j.succ)) y=0) → dot x y=0→y=(fun _=>0)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ k : Fin 3,k≠u ∧ k≠w ∧ ∃ σ,StrictSteps σ ∧
      ∃ θ : Nat→Fin ((ar u+1)+(ar w+1))→R,(∀ t i,0≤θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      HasTargetDotEdges ((1+f)+1) (fun t=>Fin.cases
        (coordinates (fun i=>Z (σ t) (Fin.addCases (A u) (A w) i)) (θ t))
        (Fin.addCases (m:=1) (fun _=>coordinates (fun i=>Z (σ t) (A k i)) ((pk k).α (σ t)))
          (fun i=>Z (σ t) (F i)))) := by
  intro inv invL vL
  obtain ⟨k,ku,kw⟩ := third_fin_three_exists u w uw
  obtain ⟨RU⟩ := ready u uz
  obtain ⟨RW⟩ := ready w wz
  obtain ⟨ratio,rp,rc,nz⟩ := opposed_line_positive_convex_ratio x (c u) (c w) neg
  have rv j : (pk u).val j+ratio*(pk w).val j=0 := by simp only [vals,rc]
  let U := fun j : Fin (ar u)=>v (A u j.succ)
  let V := fun j : Fin (ar w)=>v (A w j.succ)
  let E := joinVectors U V
  have EI : CoordinateIndependent E :=
    AwgnFieldProjection.independent_orthogonal_join U V (ti u) (ti w) (to u w uw)
  have wv : (pk w).val=(fun j=>c w*x j) := funext (vals w)
  have sx : 0<c w*c w := by
    by_cases H : 0<c w
    · exact AwgnFieldToolkit.mul_pos H H
    · have hz : 0< -(c w) := by grind only
      have P := AwgnFieldToolkit.mul_pos hz hz
      grind only
  have ppos : 0<dot (pk w).val (pk w).val := by
    rw [wv,dot_scale_left_real,dot_scale_right_real]
    have P := AwgnFieldToolkit.mul_pos sx xp
    grind only
  have po j : dot (pk w).val (E j)=0 := by
    rw [wv,dot_scale_left_real]
    have O : dot x (E j)=0 := Fin.addCases (motive:=fun j=>dot x (E j)=0)
      (fun i=>by simpa only [E,joinVectors,Fin.addCases_left] using xo u i)
      (fun i=>by simpa only [E,joinVectors,Fin.addCases_right] using xo w i) j
    rw [O,AwgnFieldToolkit.mul_zero]
  have pi := independent_orthogonal_cons (pk w).val E ppos EI po
  let C : Fin 1→Fin (ar k+1)→CentroidBlock m := fun _=>A k
  have pcspan (y : Fin (n+5)→R) (yw : ∀ i,dot (W0 i) y=0) (yo : ∀ i,dot (Fin.cases (pk w).val E i) y=0)
      (yc : ∀ (i : Fin 1) j,dot (v (C i j)) y=0) : y=(fun _=>0) := by
    apply span y yw ?_ ?_
    · intro i
      rcases three_distinct_fin_three_cover u w k i uw ku kw with h|h|h
      · subst i
        intro j
        simpa only [Fin.cases_succ,E,joinVectors,Fin.addCases_left,U] using yo (Fin.castAdd (ar w) j).succ
      · subst i
        intro j
        simpa only [Fin.cases_succ,E,joinVectors,Fin.addCases_right,V] using yo (Fin.natAdd (ar u) j).succ
      · subst i
        exact fun j=>yc 0 j.succ
    · have H := yo 0
      have E' : dot (pk w).val y=c w*dot x y := by rw [wv,dot_scale_left_real]
      change dot (pk w).val y=0 at H
      rw [E'] at H
      have K := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) nz
      have S := congrArg (fun z:R=>z*(1/c w)) H
      grind only
  obtain ⟨σ,ss,θ,θ0,θ1,ed⟩ := dual_centered_physical_simplex_target_edges_five (fun _ : Fin 1=>ar k)
    W W0 WL Z o good s K H Q S G K0 sp fr (A u) (A w) C (ag u) (ag w) (fun _=>ag k)
    (fin_join_injective_disjoint _ _ (ai u) (ai w) (dis u w uw))
    (fun _=>dis k u ku) (fun _=>dis k w kw) (fun i j ne=>False.elim (ne (Subsingleton.elim i j)))
    v ω (fun _=>az k) (pk u) (pk w) (fun _=>pk k) RU RW F fg (fun i=>fd i u) (fun i=>fd i w) (fun i _=>fd i k)
    F0 (fun _=>l k) (fun _=>lp k) (fun _=>lz k) ratio rp rv uz wz (fun _=>(oth k ku kw).1)
    (fun _=>(oth k ku kw).2) pi pcspan invL vL
  exact ⟨k,ku,kw,σ,ss,θ,θ0,θ1,ed⟩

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
