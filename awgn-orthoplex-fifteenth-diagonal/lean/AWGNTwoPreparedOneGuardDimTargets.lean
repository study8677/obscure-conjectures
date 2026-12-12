import AWGNTwoCompactRowsDimDispatch
import AWGNPreparedBoundedCrossTarget
import AWGNMixedCompactIndependentDrop
import AWGNNonacutePositiveDependenceSupport
import AWGNRegularSupportWeightExtension

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 21000000 in
theorem two_prepared_one_guard_compact_dim_targets {m n d e a b f k : Nat}
    (sz : e+(k+1)=d) (Head : Fin e→Fin d→R) (Hi : CoordinateIndependent Head)
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R) (K S : R)
    (sp : ∀ t,0<s t)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (bg : ∀ i,good (B i)) (fg : ∀ i,good (F i))
    (ba : ∀ i j,B i≠A j) (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (α : Nat→Fin a→R) (β : Nat→Fin b→R) (bp : ∀ t i,0≤β t i) (bm : ∀ t,finSum (β t)=1)
    (P : PreparedBlockCrossBudget W Z o good s K S A α)
    (Q : PreparedBlockCrossBudget W Z o good s K S B β)
    (guard : Fin d→R)
    (rn : ∀ i,dot (Head i) guard=0) (Rnz : ∃ j,guard j≠0)
    (x y : Fin d→R) (z : Fin f→Fin d→R) (Ω Ξ : R)
    (xn : ∀ i,dot (Head i) x=0) (yn : ∀ i,dot (Head i) y=0) (zn : ∀ i j,dot (Head i) (z j)=0)
    (_xN : Ω+coordSize x=1) (_yN : Ξ+coordSize y=1)
    (cap : ∀ t i j,i≠j→dot (Z t (F i)) (Z t (F j))≤K) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let V := fun t=>coordinates (fun i=>Z t (B i)) (β t)
    let VP := fun t=>orthogonalResidual (fun i=>W t (P.p i)) (P.hp t) (U t)
    let VQ := fun t=>orthogonalResidual (fun i=>W t (Q.p i)) (Q.hp t) (V t)
    let p := fun t=>compactSiteWeight (fun _ : Fin 1=>VP t) 0
    let q := fun t=>compactSiteWeight (fun _ : Fin 1=>VQ t) 0
    RealConverges p Ω → RealConverges q Ξ →
    (∀ j,RealConverges (fun t=>p t*VP t j) (x j)) →
    (∀ j,RealConverges (fun t=>q t*VQ t j) (y j)) →
    (∀ i j,RealConverges (fun t=>Z t (F i) j) (z i j)) →
    (dot guard x≤0) → (dot guard y≤0) → (∀ i,dot guard (z i)≤0) →
    HasTargetDotEdges (2+f-k) (fun t=>Fin.addCases (m:=2)
      (Fin.cases (U t) (fun _ : Fin 1=>V t)) (fun i=>Z t (F i))) ∨
      ∃ r a b : R,0≤r ∧ 0≤a ∧ 0≤b ∧ (0<a∨0<b) ∧ (0<a→Ω=0) ∧ (0<b→Ξ=0) ∧
        ∀ j,r*guard j+a*x j+b*y j=0 := by
  intro U V VP VQ p q pl ql xl yl zl rx ry rz
  let M : Nat→Fin (2+f)→Fin d→R := fun t=>Fin.addCases (m:=2) (Fin.cases (U t) (fun _ : Fin 1=>V t)) (fun i=>Z t (F i))
  let N : Nat→Fin (2+f)→Fin d→R := fun t=>Fin.addCases (m:=2) (Fin.cases (VP t) (fun _ : Fin 1=>VQ t)) (fun i=>Z t (F i))
  let L : Fin (2+f)→Fin d→R := Fin.addCases (m:=2) (Fin.cases x (fun _ : Fin 1=>y)) z
  let wt : Nat→Fin (2+f)→R := fun t=>Fin.addCases (m:=2) (Fin.cases (p t) (fun _ : Fin 1=>q t)) (fun _=>1)
  let ws : Fin (2+f)→R := Fin.addCases (m:=2) (Fin.cases Ω (fun _ : Fin 1=>Ξ)) (fun _=>1)
  let i₀ := Fin.castAdd f (0:Fin 2)
  let i₁ := Fin.castAdd f (1:Fin 2)
  have casesF (i : Fin (2+f)) : i=i₀ ∨ i=i₁ ∨ ∃ j : Fin f,i=Fin.natAdd 2 j := by
    refine Fin.addCases (motive:=fun i=>i=i₀ ∨ i=i₁ ∨ ∃ j : Fin f,i=Fin.natAdd 2 j) ?_ ?_ i
    · exact Fin.cases (motive:=fun i=>Fin.castAdd f i=i₀ ∨ Fin.castAdd f i=i₁ ∨ ∃ j : Fin f,Fin.castAdd f i=Fin.natAdd 2 j)
        (Or.inl rfl) (fun j=>Or.inr (Or.inl (congrArg (Fin.castAdd f) (congrArg Fin.succ (Subsingleton.elim j 0)))))
    · exact fun j=>Or.inr (Or.inr ⟨j,rfl⟩)
  have wp t i : 0≤wt t i := by
    rcases casesF i with rfl|rfl|⟨i,rfl⟩
    · simpa only [wt,i₀,Fin.addCases_left,Fin.cases_zero] using le_of_lt (compact_weight_positive (fun _ : Fin 1=>VP t) 0)
    · simpa only [wt,i₁,Fin.addCases_left,show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using
        le_of_lt (compact_weight_positive (fun _ : Fin 1=>VQ t) 0)
    · simp only [wt,Fin.addCases_right]; grind only
  have wL i : RealConverges (fun t=>wt t i) (ws i) := by
    rcases casesF i with rfl|rfl|⟨i,rfl⟩
    · exact pl
    · exact ql
    · simpa only [wt,ws,Fin.addCases_right] using limit_const (1:R)
  have wL0 i : 0≤ws i := limit_preserves_le _ _ _ _ (limit_const 0) (wL i) ⟨0,fun t _=>wp t i⟩
  have ls i j : RealConverges (fun t=>wt t i*N t i j) (L i j) := by
    rcases casesF i with rfl|rfl|⟨i,rfl⟩
    · exact xl j
    · exact yl j
    · simpa only [wt,N,L,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using zl i j
  have ln i j : dot (Head i) (L j)=0 := by
    rcases casesF j with rfl|rfl|⟨j,rfl⟩
    · exact xn i
    · exact yn i
    · simpa only [L,Fin.addCases_right] using zn i j
  have LR i j (ne : i≠j) : RelativeScoreTail (fun t=>dot (M t i) (M t j)) (fun t=>dot (N t i) (N t j)) K := by
    rcases casesF i with rfl|rfl|⟨i,rfl⟩ <;> rcases casesF j with rfl|rfl|⟨j,rfl⟩
    · exact False.elim (ne rfl)
    · exact two_prepared_blocks_relative_score W Z o good s sp K S A B bg ba α β bp bm P Q
    · simpa only [M,N,i₀,Fin.addCases_left,Fin.addCases_right,Fin.cases_zero] using P.external_relative _ (fg j) (fa j)
    · exact relative_score_tail_swap_dot _ _ _ _ K (two_prepared_blocks_relative_score W Z o good s sp K S A B bg ba α β bp bm P Q)
    · exact False.elim (ne rfl)
    · simpa only [M,N,i₁,Fin.addCases_left,Fin.addCases_right,show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using Q.external_relative _ (fg j) (fb j)
    · simpa only [M,N,i₀,Fin.addCases_left,Fin.addCases_right,Fin.cases_zero] using relative_score_tail_swap_dot _ _ _ _ K (P.external_relative _ (fg i) (fa i))
    · simpa only [M,N,i₁,Fin.addCases_left,Fin.addCases_right,show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using relative_score_tail_swap_dot _ _ _ _ K (Q.external_relative _ (fg i) (fb i))
    · simp only [M,N,Fin.addCases_right]
      exact ⟨fun t=>cap t i j (fun h=>ne (congrArg (Fin.natAdd 2) h)),
        (fun _=>0),(fun _=>0),(fun _=>AwgnFieldToolkit.le_refl),(fun _=>AwgnFieldToolkit.le_refl),
        limit_const 0,limit_const 0,(fun t=>by unfold realAbs;split <;> grind only)⟩
  let F0 : Fin 1→Fin d→R := fun _=>guard
  have ind0 : CoordinateIndependent F0 := by
    have p : 0<dot guard guard := by
      have hp := AwgnFieldProjection.dot_self_nonneg guard
      obtain ⟨u,uz⟩ := Rnz
      apply Classical.byContradiction
      intro no
      exact uz (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) u)
    exact one_row_independent_of_positive guard p
  have ra i : dot guard (L i)≤0 := by
    rcases casesF i with rfl|rfl|⟨i,rfl⟩
    · exact rx
    · exact ry
    · simpa only [L,Fin.addCases_right] using rz i
  by_cases ind : ∀ z (E : Fin z→Fin (2+f)),Function.Injective E→(∀ i,ws (E i)=0)→
      CoordinateIndependent (AwgnFieldProjection.joinVectors F0 (fun i=>L (E i)))
  · exact Or.inl (mixed_compact_target_of_independent_zero_profiles sz Head Hi M N L F0 wt ws K
      wp wL0 wL ls ln (fun i _=>rn i) (fun u v ne=>False.elim (ne (Subsingleton.elim u v)))
      (fun _ j=>ra j) LR ind)
  · have use : ∃ (z : Nat) (E : Fin z→Fin (2+f)),Function.Injective E ∧ (∀ i,ws (E i)=0) ∧
        ¬CoordinateIndependent (AwgnFieldProjection.joinVectors F0 (fun i=>L (E i))) := by
      apply Classical.byContradiction
      intro no
      apply ind
      intro z E Ei Ez
      apply Classical.byContradiction
      intro dep
      exact no ⟨z,E,Ei,Ez,dep⟩
    obtain ⟨z,E,Ei,Ez,dep⟩ := use
    let G := AwgnFieldProjection.joinVectors F0 (fun i=>L (E i))
    have off i j (ne : i≠j) : dot (G i) (G j)≤0 := by
      revert ne
      refine Fin.addCases (motive:=fun i=>i≠j→dot (G i) (G j)≤0) ?_ ?_ i
      · intro i
        refine Fin.addCases (motive:=fun j=>Fin.castAdd z i≠j→dot (G (Fin.castAdd z i)) (G j)≤0) ?_ ?_ j
        · intro j h;exact False.elim (h (congrArg (Fin.castAdd z) (Subsingleton.elim i j)))
        · intro j _
          simpa only [G,F0,AwgnFieldProjection.joinVectors,Fin.addCases_left,Fin.addCases_right] using ra (E j)
      · intro i
        refine Fin.addCases (motive:=fun j=>Fin.natAdd 1 i≠j→dot (G (Fin.natAdd 1 i)) (G j)≤0) ?_ ?_ j
        · intro j _
          simpa only [G,F0,AwgnFieldProjection.joinVectors,Fin.addCases_left,Fin.addCases_right,AwgnFieldProjection.dot_comm] using ra (E i)
        · intro j ne
          have ij : E i≠E j := fun h=>ne (congrArg (Fin.natAdd 1) (Ei h))
          have h := normalized_relative_pair_score_nonpositive _ (fun t=>N t (E i)) (fun t=>N t (E j))
            (fun t=>wt t (E i)) (fun t=>wt t (E j)) K (ws (E i)) (ws (E j)) (L (E i)) (L (E j))
            (LR _ _ ij) (fun t=>wp t _) (fun t=>wp t _) (wL _) (wL _) (by rw [Ez i,AwgnFieldToolkit.zero_mul])
            (ls _) (ls _)
          simpa only [G,AwgnFieldProjection.joinVectors,Fin.addCases_right] using h
    obtain ⟨c,c0,cp,cz,_,_⟩ := dependent_nonacute_has_positive_support G off dep
    let p0 := fun i=>c (Fin.natAdd 1 i)
    let W : Fin (2+f)→R := extendRegularWeight E p0
    have W0 i : 0≤W i := by
      by_cases h : ∃ j,E j=i
      · obtain ⟨j,rfl⟩ := h
        rw [show W (E j)=p0 j from extend_regular_weight_at_active E Ei p0 j]
        exact c0 _
      · rw [show W i=0 from extend_regular_weight_at_inactive E p0 i (fun j e=>h ⟨j,e⟩)]
        exact AwgnFieldToolkit.le_refl
    have Wa i (pos : 0<W i) : ws i=0 := by
      by_cases h : ∃ j,E j=i
      · obtain ⟨j,rfl⟩ := h
        exact Ez j
      · rw [show W i=0 from extend_regular_weight_at_inactive E p0 i (fun j e=>h ⟨j,e⟩)] at pos
        grind only
    have wz i : W (Fin.natAdd 2 i)=0 := by
      have a := W0 (Fin.natAdd 2 i)
      have b : ¬0<W (Fin.natAdd 2 i) := by
        intro h
        have H : (1:R)=0 := by simpa only [ws,Fin.addCases_right] using Wa _ h
        grind only
      grind only
    have E0 j : c (Fin.castAdd z (0:Fin 1))*guard j+W i₀*x j+W i₁*y j=0 := by
      have H := congrFun cz j
      rw [show G=AwgnFieldProjection.joinVectors F0 (fun i=>L (E i)) from rfl,AwgnFieldProjection.join_coordinates] at H
      have H₀ := congrFun (extend_regular_weight_coordinates E p0 L) j
      change coordinates L W j=coordinates _ p0 j at H₀
      rw [←H₀] at H
      have Left : coordinates F0 (fun i=>c (Fin.castAdd z i)) j=c (Fin.castAdd z (0:Fin 1))*guard j := by
        simp only [coordinates,F0,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      rw [Left] at H
      have Right : coordinates L W j=W i₀*x j+W i₁*y j := by
        unfold coordinates
        rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=f)]
        simp only [wz,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
        rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
          AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
        rfl
      rw [Right] at H
      grind only
    have nz : 0<W i₀∨0<W i₁ := by
      apply Classical.byContradiction
      intro h
      have a : W i₀=0 := by have v:=W0 i₀;have n:=fun p:0<W i₀=>h (Or.inl p);grind only
      have b : W i₁=0 := by have v:=W0 i₁;have n:=fun p:0<W i₁=>h (Or.inr p);grind only
      obtain ⟨j,jp⟩ := Rnz
      have H := E0 j
      rw [a,b,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_mul,
        AwgnFieldToolkit.add_zero,AwgnFieldToolkit.add_zero] at H
      have c' : c (Fin.castAdd z (0:Fin 1))=0 := by grind only
      have WW i : W i=0 := by
        rcases casesF i with rfl|rfl|⟨i,rfl⟩
        · exact a
        · exact b
        · exact wz i
      obtain ⟨u,up⟩ := cp
      exact Fin.addCases (motive:=fun u=>0<c u→False)
        (fun i h=>by rw [Subsingleton.elim i 0,c'] at h;grind only)
        (fun i h=>by
          have M := extend_regular_weight_at_active E Ei p0 i
          change W (E i)=c (Fin.natAdd 1 i) at M
          rw [WW] at M
          grind only) u up
    exact Or.inr ⟨c (Fin.castAdd z (0:Fin 1)),W i₀,W i₁,c0 _,W0 _,W0 _,nz,Wa _,Wa _,E0⟩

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
