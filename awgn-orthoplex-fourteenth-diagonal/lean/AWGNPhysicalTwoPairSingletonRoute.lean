import AWGNPhysicalTwoPairInitialPackets
import AWGNThreeReferenceOneSidedLine
import AWGNPhysicalCompanionScoreGlue

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

private theorem exact_pair_score_tail (X : Nat→R) (K : R) (h : ∀ t,X t≤K) :
    RelativeScoreTail X X K := by
  apply zero_additive_relative_score_tail X X (fun _=>0) K (fun _=>AwgnFieldToolkit.le_refl) (limit_const 0)
  intro t
  refine ⟨h t, ?_⟩
  have E : X t-X t=0 := by grind only
  rw [E,AwgnFieldToolkit.zero_mul]
  have E0 : realAbs (0:R)=0 := by unfold realAbs;split <;> grind only
  rw [E0]
  exact AwgnFieldToolkit.le_refl

private theorem comm_pair_score_tail {d : Nat} (U V P Q : Nat→Fin d→R) {K : R}
    (h : RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Q t)) K) :
    RelativeScoreTail (fun t=>dot (V t) (U t)) (fun t=>dot (Q t) (P t)) K := by
  simpa only [dot_comm (V _) (U _),dot_comm (Q _) (P _)] using h


set_option maxHeartbeats 4200000 in
theorem physical_two_pair_singleton_route {m n f : Nat}
    (W : Nat→Fin n→Fin (n+3)→R) (W0 : Fin n→Fin (n+3)→R)
    (o : Fin n→CentroidBlock m) (A B : Fin 2→CentroidBlock m)
    (Z : Nat→CentroidBlock m→Fin (n+3)→R) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K S : R) (v : CentroidBlock m→Fin (n+3)→R)
    (a : PhysicalPairInitialPacket W W0 o A Z good s K S v)
    (b : PhysicalPairInitialPacket W W0 o B Z good s K S v)
    (bg : ∀ i,good (B i)) (ba : ∀ i j,B i≠A j) (s0 : ∀ t,0≤s t)
    (T : CentroidBlock m) (tg : good T) (ta : ∀ i,T≠A i) (tb : ∀ i,T≠B i)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i))
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (ft : ∀ i,F i≠T)
    (fi : ∀ i j,F i=F j→i=j)
    (X : Fin f→Fin (n+3)→R) (xl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (X i j))
    (cap : ∀ t D E,good D→good E→D≠E→dot (Z t D) (Z t E)≤K)
    (Wo : ∀ i,dot (W0 i) (W0 i)=1) (Woo : ∀ i j,i≠j→dot (W0 i) (W0 j)=0)
    (ab : dot (v (A 0)) b.q=0) (baq : dot (v (B 0)) a.q=0)
    (fn : ∀ i j,dot (W0 j) (X i)=0)
    (fa0 : ∀ i,dot (v (A 0)) (X i)=0) (fb0 : ∀ i,dot (v (B 0)) (X i)=0)
    (ei : CoordinateIndependent (Fin.cases (v T) (Fin.cases (v (A 0)) (fun _ : Fin 1=>v (B 0)))))
    (en : ∀ D,D=T ∨ D=A 0 ∨ D=B 0→∀ j,dot (W0 j) (v D)=0)
    (ast : dot (v (A 0)) (v T)=0) (bst : dot (v (B 0)) (v T)=0) (tp : 0<dot (v T) (v T))
    (ω : CentroidBlock m→R) (fp : ∀ i,0<ω (F i))
    (fw : ∀ i,RealConverges (fun t=>rawCentroidInverse Z t (F i)) (ω (F i)))
    (fm : ∀ i,ω (F i)+coordSize (fun j=>ω (F i)*X i j)=1)
    (tL : RealConverges (fun t=>rawCentroidInverse Z t T) 0)
    (tv : ∀ j,RealConverges (fun t=>rawCentroidInverse Z t T*Z t T j) (v T j)) :
    let U : Nat→Option (Option (Fin f))→Fin (n+3)→R := fun t=>fun
      | none=>a.rawMean t
      | some none=>b.rawMean t
      | some (some i)=>Z t (F i)
    (∀ i j,i≠j→∃ h,0≤h ∧ RealConverges (fun t=>dot (U t i) (U t j)) h) ∨
    ((∀ i,X i=(fun _=>0)) ∧
      ((a.L=0 ∧ ∃ c:R,c<0 ∧ (∀ j,a.q j=c*v T j) ∧
         ∀ j,RealConverges (fun t=>b.projected t j) 0) ∨
       (b.L=0 ∧ ∃ c:R,c<0 ∧ (∀ j,b.q j=c*v T j) ∧
         ∀ j,RealConverges (fun t=>a.projected t j) 0))) := by
  intro U
  let P : Nat→Option (Option (Fin f))→Fin (n+3)→R := fun t=>fun
    | none=>a.projected t
    | some none=>b.projected t
    | some (some i)=>Z t (F i)
  let q : Option (Option (Fin f))→Fin (n+3)→R := fun
    | none=>a.q
    | some none=>b.q
    | some (some i)=>X i
  let E : Fin 3→Fin (n+3)→R := Fin.cases (v T) (Fin.cases (v (A 0)) (fun _ : Fin 1=>v (B 0)))
  have nE (i : Fin 3) j : dot (W0 j) (E i)=0 :=
    Fin.cases (en _ (Or.inl rfl) j) (fun i=>Fin.cases (en _ (Or.inr (Or.inl rfl)) j)
      (fun _=>en _ (Or.inr (Or.inr rfl)) j) i) i
  have sE (i : Fin 3) : i≠0→dot (E i) (E 0)=0 :=
    Fin.cases (fun ne=>False.elim (ne rfl)) (fun i=>Fin.cases ast (fun _=>bst) i |> fun h _=>h) i
  have pE i (j : Fin 3) : j≠0→dot (E j) (q i)=0 := by
    rcases i with _|(_|i)
    · exact Fin.cases (fun ne=>False.elim (ne rfl))
        (fun j=>fun _=>Fin.cases a.q_own (fun _=>baq) j) j
    · exact Fin.cases (fun ne=>False.elim (ne rfl))
        (fun j=>fun _=>Fin.cases ab (fun _=>b.q_own) j) j
    · exact Fin.cases (fun ne=>False.elim (ne rfl))
        (fun j=>fun _=>Fin.cases (fa0 i) (fun _=>fb0 i) j) j
  have pair (i j : Option (Option (Fin f))) (ne : i≠j) :
      RelativeScoreTail (fun t=>dot (U t i) (U t j)) (fun t=>dot (P t i) (P t j)) K := by
    rcases i with _|(_|i) <;> rcases j with _|(_|j)
    · exact False.elim (ne rfl)
    · exact a.cross_tail b bg ba s0
    · exact a.external_tail _ (fg j) (fa j)
    · exact comm_pair_score_tail _ _ _ _ (a.cross_tail b bg ba s0)
    · exact False.elim (ne rfl)
    · exact b.external_tail _ (fg j) (fb j)
    · exact comm_pair_score_tail _ _ _ _ (a.external_tail _ (fg i) (fa i))
    · exact comm_pair_score_tail _ _ _ _ (b.external_tail _ (fg i) (fb i))
    · exact exact_pair_score_tail _ _ (fun t=>cap t _ _ (fg i) (fg j)
        (fun h=>ne (congrArg (fun x=>some (some x)) (fi i j h))))
  have single (i : Option (Option (Fin f))) :
      RelativeScoreTail (fun t=>dot (U t i) (Z t T)) (fun t=>dot (P t i) (Z t T)) K := by
    rcases i with _|(_|i)
    · exact a.external_tail _ tg ta
    · exact b.external_tail _ tg tb
    · exact exact_pair_score_tail _ _ (fun t=>cap t _ _ (fg i) tg (ft i))
  -- Finite groups must also be compactified; using constant weight 1 would
  -- lose the compact mass identity if their limit were nonzero.
  let wf (i : Fin f) := fun t=>rawCentroidInverse Z t (F i)
  let lf (i : Fin f) := ω (F i)
  let w' : Nat→Option (Option (Fin f))→R := fun t=>fun
    | none=>a.weight t
    | some none=>b.weight t
    | some (some i)=>wf i t
  let L' : Option (Option (Fin f))→R := fun
    | none=>a.L
    | some none=>b.L
    | some (some i)=>lf i
  let q' : Option (Option (Fin f))→Fin (n+3)→R := fun
    | none=>a.q
    | some none=>b.q
    | some (some i)=>fun j=>lf i*X i j
  have lfL i : RealConverges (wf i) (lf i) := fw i
  have lfp i : 0<lf i := fp i
  have qfL i j : RealConverges (fun t=>wf i t*Z t (F i) j) (lf i*X i j) :=
    limit_mul _ _ _ _ (lfL i) (xl i j)
  have wL' i : RealConverges (fun t=>w' t i) (L' i) := by
    rcases i with _|(_|i)
    · exact a.L_limit
    · exact b.L_limit
    · exact lfL i
  have qL' i j : RealConverges (fun t=>w' t i*P t i j) (q' i j) := by
    rcases i with _|(_|i)
    · exact a.q_limit j
    · exact b.q_limit j
    · exact qfL i j
  have mass i : L' i+coordSize (q' i)=1 := by
    rcases i with _|(_|i)
    · exact a.q_mass
    · exact b.q_mass
    · exact fm i
  have pp i j : dot (W0 j) (q' i)=0 := by
    rcases i with _|(_|i)
    · exact a.q_normal j
    · exact b.q_normal j
    · change dot (W0 j) (fun l=>lf i*X i l)=0
      rw [dot_scale_right_real,fn,AwgnFieldToolkit.mul_zero]
  have pE' i j (jn : j≠(0:Fin 3)) : dot (E j) (q' i)=0 := by
    rcases i with _|(_|i)
    · exact pE none j jn
    · exact pE (some none) j jn
    · change dot (E j) (fun l=>lf i*X i l)=0
      rw [dot_scale_right_real,pE (some (some i)) j jn,AwgnFieldToolkit.mul_zero]
  have Rte := singleton_three_reference_macro_routes W0 E Wo Woo ei nE sE tp U P
    (fun t=>Z t T) (fun t=>rawCentroidInverse Z t T) w' L' q' K
    (fun t=>le_of_lt (compact_weight_positive _ _)) tL tv
    (fun t i=>by rcases i with _|(_|i) <;> exact le_of_lt (compact_weight_positive _ _))
    (fun i=>by rcases i with _|(_|i);exact a.L0;exact b.L0;exact le_of_lt (lfp i))
    wL' qL' mass pp pE' pair single
  rcases Rte with H|⟨i,I,c,hc,iq,rest⟩
  · exact Or.inl H
  · have lim0 (ii : ∀ j,i≠some (some j)) (j : Fin f) : X j=(fun _=>0) := by
      funext x
      have H := (rest (some (some j)) (Ne.symm (ii j))).2.2 x
      exact limit_unique _ _ _ (xl j x) H
    rcases i with _|(_|i)
    · exact Or.inr ⟨lim0 (fun _ h=>by cases h),Or.inl
        ⟨I,c,hc,iq,(rest (some none) (by intro h;cases h)).2.2⟩⟩
    · exact Or.inr ⟨lim0 (fun _ h=>by cases (Option.some.inj h)),Or.inr
        ⟨I,c,hc,iq,(rest none (by intro h;cases h)).2.2⟩⟩
    · have H := lfp i
      change lf i=0 at I
      exact False.elim ((show lf i≠0 by grind only) I)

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
