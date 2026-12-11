import AWGNSingletonMixedNormalPlane

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm)
open AwgnFieldToolkit (mul_nonneg mul_pos)

def MixedMacroLimitEdges {d k : Nat}
    (U : Nat→Fin d→R) (F : Nat→Fin k→Fin d→R) : Prop :=
  ∃ E : List (Fin (k+1)×Fin (k+1)), k*(k-1)≤2*E.length ∧
    NoMixedOrientation E ∧ (∀ x∈E,x.1≠x.2) ∧
    ∃ V : Fin (k+1)×Fin (k+1)→R,
      let M : Nat→Fin (k+1)→Fin d→R := fun t=>Fin.cases (U t) (F t)
      (∀ x∈E,RealConverges (fun t=>dot (M t x.1) (M t x.2)) (V x)) ∧
      0≤realListSum E V

theorem mixed_macro_limit_selector_or_degenerate {n k : Nat}
    (U P S : Nat→Fin (n+3)→R) (F : Nat→Fin k→Fin (n+3)→R)
    (w u a : Nat→R) (K W : R) (e v q : Fin (n+3)→R) (z : Fin k→Fin (n+3)→R)
    (W0 : 0≤W) (wl : RealConverges w W) (ul : RealConverges u 0)
    (w0 : ∀ t,0≤w t) (u0 : ∀ t,0≤u t) (a0 : ∀ t,0≤a t) (al : RealConverges a 0)
    (vL : ∀ j,RealConverges (fun t=>w t*P t j) (v j))
    (qL : ∀ j,RealConverges (fun t=>u t*S t j) (q j))
    (fL : ∀ i j,RealConverges (fun t=>F t i j) (z i j))
    (eh : ∀ i : Fin n,e (Fin.castAdd 3 i)=0) (ep : 0<dot e e)
    (vh : InCommonNormalPlane e v) (qh : InCommonNormalPlane e q) (qp : 0<dot q q)
    (zh : ∀ i,InCommonNormalPlane e (z i)) (pol : ∀ i,dot q (z i)≤0)
    (S_cap : ∀ t,dot (U t) (S t)≤K) (F_cap : ∀ t i,dot (U t) (F t i)≤K)
    (S_err : ∀ t,realAbs (dot (U t) (S t)-dot (P t) (S t))≤a t*(K-dot (U t) (S t)))
    (F_err : ∀ t i,realAbs (dot (U t) (F t i)-dot (P t) (F t i))≤a t*(K-dot (U t) (F t i))) :
    MixedMacroLimitEdges U F ∨
      (W=0 ∧ dot v q≤0 ∧ dot q q*dot v v-dot q v*dot q v≤0 ∧ ∃ i j,dot (z i) (z j)<0) := by
  classical
  have pq : dot v q≤0 := compact_polar_from_relative_scores U P S w u a K W 0 v q
    wl ul (by grind only) w0 u0 al vL qL S_cap S_err
  by_cases wp : 0<W
  · left
    let x := fun j=> (1/W)*v j
    have xL j : RealConverges (fun t=>P t j) (x j) := by
      have T := recovery_limit_when_weight_positive _ _ _ _ wp wl (vL j)
      have E : v j/W=x j := by dsimp [x];grind only
      rwa [E] at T
    have xh := scaled_normal_plane e v (1/W) vh
    have px : dot q x≤0 := by
      unfold x
      rw [dot_scale_right_real,dot_comm q]
      have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_left pq
        (AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ wp))
      grind only
    let Z : Fin (k+1)→Fin (n+3)→R := Fin.cases x z
    obtain ⟨E,C,D,N,T⟩ := common_plane_bounded_macro_selector e q Z eh ep qh qp
      (fun i=>Fin.cases xh zh i) (fun i=>Fin.cases px pol i)
    refine ⟨E,C,D,N,fun e=>dot (Z e.1) (Z e.2),?_,T⟩
    have cross i : RealConverges (fun t=>dot (U t) (F t i)) (dot x (z i)) :=
      raw_score_limit_of_projected K _ al (limit_const 0) a0 (fun _=>AwgnFieldToolkit.le_refl)
        (fun t=>F_cap t i) (limit_dot _ _ _ _ xL (fL i)) (fun t=>by rw [AwgnFieldToolkit.add_zero];exact F_err t i)
    intro e he
    have E := N e he
    rcases e with ⟨i,j⟩
    revert E
    refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
    · intro H; exact False.elim (H rfl)
    · intro _; exact cross j
    · intro _
      simpa only [Z,Fin.cases_succ,Fin.cases_zero,dot_comm (F _ _),dot_comm (z i) x] using cross i
    · intro _; exact limit_dot _ _ _ _ (fL i) (fL j)
  · have WZ : W=0 := by grind only
    have fq i : dot v (z i)≤0 := compact_polar_from_relative_scores U P (fun t=>F t i) w (fun _=>1) a K W 1 v (z i)
      wl (limit_const 1) (by rw [WZ,AwgnFieldToolkit.zero_mul]) w0 (fun _=>by grind only) al vL
      (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using fL i j) (fun t=>F_cap t i) (fun t=>F_err t i)
    by_cases G : ∀ i j,0≤dot (z i) (z j)
    · left
      let E := withinList (List.finRange k)
      let push := fun e : Fin k×Fin k=>(e.1.succ,e.2.succ)
      let B := E.map push
      have C := within_list_count (List.finRange k)
      have C' : k*(k-1)≤2*B.length := by
        simp only [B,List.length_map,E,List.length_finRange] at C ⊢
        cases k with
        | zero => simp
        | succ k =>
          rw [Nat.add_sub_cancel]
          rw [Nat.mul_succ (k+1) k] at C
          omega
      have dup := within_oriented_unique (List.finRange k) (List.nodup_finRange k)
      have no e (em : e∈E) : e.1≠e.2 :=
        (within_pair_mem (List.finRange k) e em).2.2 (List.nodup_finRange k)
      have BD : NoMixedOrientation B := by
        apply List.pairwise_map.mpr
        apply dup.imp
        intro x y H
        constructor
        · intro A
          apply H.1
          exact Prod.ext (Fin.succ_inj.mp (congrArg Prod.fst A)) (Fin.succ_inj.mp (congrArg Prod.snd A))
        · intro A
          apply H.2
          exact Prod.ext (Fin.succ_inj.mp (congrArg Prod.fst A)) (Fin.succ_inj.mp (congrArg Prod.snd A))
      let Z : Fin (k+1)→Fin (n+3)→R := Fin.cases (fun _=>0) z
      refine ⟨B,C',BD,?_,fun e=>dot (Z e.1) (Z e.2),?_,?_⟩
      · intro e he
        obtain ⟨i,im,rfl⟩ := List.mem_map.mp he
        exact fun H=>no i im (Fin.succ_inj.mp H)
      · intro e he
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
        exact limit_dot _ _ _ _ (fL i.1) (fL i.2)
      · have A := PlanarAux.planar_fold_nonneg E (fun i=>dot (z i.1) (z i.2)) (fun e _=>G e.1 e.2)
        simpa only [B,realListSum,List.map_map,Function.comp_def,push,Z,Fin.cases_succ] using A
    · right
      refine ⟨WZ,pq,?_,?_⟩
      · by_cases det : 0<dot q q*dot v v-dot q v*dot q v
        · exact False.elim (G (common_plane_independent_polar_products e q v z eh ep qh vh qp zh pol fq
            (by rwa [dot_comm q]) det))
        · grind only
      · simp only [Classical.not_forall] at G
        obtain ⟨i,j,H⟩ := G
        exact ⟨i,j,by grind only⟩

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
