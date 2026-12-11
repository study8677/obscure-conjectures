import AWGNScaledOwnerShrinkConsequences

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

structure OwnerScaleFamily {a b : Nat} (g : Fin a→Fin b) (s : Nat→R)
    (α θ N : Nat→Fin a→R) (w lam L P : Nat→Fin b→R)
    (D : Nat→Fin b→Fin b→R) : Prop where
  sp : ∀ t,0<s t
  ap : ∀ t i,0<α t i
  tp : ∀ t i,0<θ t i
  tm : ∀ t,finSum (θ t)=1
  wp : ∀ t G,0<w t G
  lp : ∀ t G,0<lam t G
  n0 : ∀ t i,0≤N t i
  L0 : ∀ t G,0≤L t G
  lo : ∀ t i,lam t (g i)*α t i≤2*θ t i
  hi : ∀ t i,θ t i≤2*(lam t (g i)*α t i)
  nL : ∀ t i,N t i≤L t (g i)*α t i
  nP : ∀ t i,α t i*N t i≤P t (g i)
  g0 : ∀ t i j,g i≠g j→0≤D t (g i) (g j)
  small : ∀ G,RealConverges (fun t=>s t*s t*L t G*P t G) 0
  smallL : ∀ G,RealConverges (fun t=>s t*s t*L t G) 0
  shrN : ∀ i,RealConverges (fun t=>s t*N t i) 0
  shrS : RealConverges s 0
  room : ∀ i,RealConverges (fun t=>s t/(w t (g i)*α t i)) 0
  roomG : ∀ G,RealConverges (fun t=>s t/w t G) 0
  massG : ∀ G,RealConverges (fun t=>w t G/lam t G) 0
  crossGap : ∀ G H,G≠H→∃ z,RealConverges (fun t=>w t G*w t H*D t G H) z
  crossRatio : ∀ G H,G≠H→∃ r,RealConverges (fun t=>w t G*(lam t H/lam t G)/w t H) r

set_option maxHeartbeats 1800000 in
theorem owned_group_entry_limit {a b : Nat} (g : Fin a→Fin b) (s : Nat→R)
    (α θ N : Nat→Fin a→R) (w lam L P : Nat→Fin b→R) (D : Nat→Fin b→Fin b→R)
    (S : OwnerScaleFamily g s α θ N w lam L P D)
    (i j : Fin a) (E : Nat→R) (H G : R) (H0 : 0≤H) (G0 : 0≤G)
    (same : g i=g j→∀ t,realAbs (E t)≤H*(s t*s t)*N t i*N t j)
    (cross : g i≠g j→∀ t,realAbs (E t)*(α t i*α t j)≤G*(s t*s t)*D t (g i) (g j)) :
    RealConverges (fun t=>realAbs (E t)*(θ t j/s t)/(θ t i/s t)) 0 := by
  by_cases e : g i=g j
  · exact scaled_same_owner_entries_vanish s (fun t=>lam t (g i)) (fun t=>α t i) (fun t=>α t j)
      (fun t=>θ t i) (fun t=>θ t j) (fun t=>N t i) (fun t=>N t j)
      (fun t=>L t (g i)) (fun t=>P t (g i)) E H
      S.sp (fun t=>S.lp t _) (fun t=>S.ap t _) (fun t=>S.ap t _) (fun t=>S.tp t _) (fun t=>S.tp t _)
      (fun t=>S.n0 t _) (fun t=>S.n0 t _) H0 (fun t=>S.L0 t _) (fun t=>S.lo t i)
      (fun t=>by rw [e];exact S.hi t j) (fun t=>S.nL t i)
      (fun t=>by rw [e];exact S.nP t j) (same e) (S.small _)
  · obtain ⟨d,dl⟩ := S.crossGap _ _ e
    obtain ⟨r,rl⟩ := S.crossRatio _ _ e
    exact scaled_distinct_owner_entries_vanish s (fun t=>lam t (g i)) (fun t=>lam t (g j))
      (fun t=>α t i) (fun t=>α t j) (fun t=>θ t i) (fun t=>θ t j)
      (fun t=>w t (g i)) (fun t=>w t (g j)) E (fun t=>D t (g i) (g j)) G d r
      S.sp (fun t=>S.lp t _) (fun t=>S.lp t _) (fun t=>S.ap t _) (fun t=>S.tp t _) (fun t=>S.tp t _)
      (fun t=>S.wp t _) (fun t=>S.wp t _) G0 (fun t=>S.g0 t i j e)
      (fun t=>S.lo t i) (fun t=>S.hi t j) (cross e) dl rl (S.room i)

set_option maxHeartbeats 2600000 in
theorem physical_multi_owner_gram_vanish {n a b d : Nat}
    (W : Nat→Fin n→Fin d→R) (o : Fin n→Option (Fin a)) (g : Fin a→Fin b) (s : Nat→R)
    (α θ N : Nat→Fin a→R) (w lam L P : Nat→Fin b→R) (D : Nat→Fin b→Fin b→R)
    (S : OwnerScaleFamily g s α θ N w lam L P D)
    (Nw : Nat→Fin n→R) (H G M : R) (H0 : 0≤H) (G0 : 0≤G) (M0 : 0≤M)
    (Nw0 : ∀ t i,0≤Nw t i)
    (owned : ∀ t i j,o i=some j→Nw t i=N t j)
    (free : ∀ t i,o i=none→Nw t i≤M)
    (coarse : ∀ t i j,realAbs (axisDefect (W t) i j)≤H*(s t*s t)*Nw t i*Nw t j)
    (sharp : ∀ t i j u v,o i=some u→o j=some v→g u≠g v→
      realAbs (axisDefect (W t) i j)*(α t u*α t v)≤G*(s t*s t)*D t (g u) (g v)) :
    let ρ := fun t i=>match o i with
      | some j=>θ t j/s t
      | none=>1
    ∀ i j,RealConverges (fun t=>realAbs (axisDefect (W t) i j)*ρ t j/ρ t i) 0 := by
  intro ρ i j
  have t1 t i : θ t i≤1 := by
    have H := nonnegative_finSum_term_le (θ t) (fun j=>le_of_lt (S.tp t j)) i
    rwa [S.tm] at H
  cases I:o i <;> cases J:o j
  · have sq := limit_mul _ _ _ _ S.shrS S.shrS
    rw [AwgnFieldToolkit.zero_mul] at sq
    have lim := dual_scale_const_limit _ (H*M*M) sq
    have Z : RealConverges (fun t=>realAbs (axisDefect (W t) i j)) 0 := by
      apply scaled_bound_limit_zero _ _ lim (fun t=>(realAbs_bounds _).1)
      intro t
      have a := coarse t i j
      have hi := free t i I
      have hj := free t j J
      have c := mul_nonneg H0 (mul_nonneg (le_of_lt (S.sp t)) (le_of_lt (S.sp t)))
      have d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi c) (Nw0 t j)
      have e := mul_le_mul_of_nonneg_left hj (mul_nonneg c M0)
      grind only
    simpa only [ρ,I,J,Lean.Grind.Semiring.mul_one,show ∀ x:R,x/1=x by intro x;grind only] using Z
  · rename_i v
    have Z := scaled_free_to_home_entries_vanish s (fun t=>θ t v) (fun t=>Nw t i) (fun t=>N t v)
      (fun t=>axisDefect (W t) i j) H M S.sp (fun t=>le_of_lt (S.tp t v)) (fun t=>t1 t v)
      (fun t=>Nw0 t i) (fun t=>S.n0 t v) H0 (fun t=>free t i I)
      (fun t=>by have C:=coarse t i j;rwa [owned t j v J] at C) (S.shrN v)
    simpa only [ρ,I,J,show ∀ x:R,x/1=x by intro x;grind only] using Z
  · rename_i u
    have Z := scaled_home_to_free_entries_vanish s (fun t=>lam t (g u)) (fun t=>α t u) (fun t=>θ t u)
      (fun t=>N t u) (fun t=>Nw t j) (fun t=>L t (g u)) (fun t=>w t (g u)) (fun t=>axisDefect (W t) i j)
      H M S.sp (fun t=>S.tp t u) (fun t=>S.wp t _) (fun t=>S.lp t _) (fun t=>S.L0 t _)
      (fun t=>Nw0 t j) H0 (fun t=>free t j J) (fun t=>S.lo t u) (fun t=>S.nL t u)
      (fun t=>by have C:=coarse t i j;rwa [owned t i u I] at C)
      (S.smallL _) (S.roomG _) (S.massG _)
    simpa only [ρ,I,J,Lean.Grind.Semiring.mul_one] using Z
  · rename_i u v
    have Z := owned_group_entry_limit g s α θ N w lam L P D S u v (fun t=>axisDefect (W t) i j)
      H G H0 G0
      (fun _ t=>by have C:=coarse t i j;rwa [owned t i u I,owned t j v J] at C)
      (fun h t=>sharp t i j u v I J h)
    simpa only [ρ,I,J] using Z

set_option maxHeartbeats 2100000 in
theorem physical_multi_owner_forcing_vanish {n a b d : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→Fin a→Fin d→R)
    (o : Fin n→Option (Fin a)) (g : Fin a→Fin b) (s : Nat→R)
    (α θ N : Nat→Fin a→R) (w lam L P : Nat→Fin b→R) (D : Nat→Fin b→Fin b→R)
    (S : OwnerScaleFamily g s α θ N w lam L P D)
    (Nw : Nat→Fin n→R) (Q G M : R) (Q0 : 0≤Q) (G0 : 0≤G)
    (_Nw0 : ∀ t i,0≤Nw t i)
    (owned : ∀ t i j,o i=some j→Nw t i=N t j)
    (free : ∀ t i,o i=none→Nw t i≤M)
    (coarse : ∀ t i j,realAbs (dot (W t j) (Z t i))≤Q*s t*Nw t j*N t i)
    (sharp : ∀ t i j u,o j=some u→g u≠g i→
      realAbs (dot (W t j) (Z t i))*(α t u*α t i)≤G*s t*D t (g u) (g i)) :
    let ρ := fun t j=>match o j with
      | some i=>θ t i/s t
      | none=>1
    ∀ i j,RealConverges (fun t=>realAbs (dot (W t j) (Z t i))*θ t i/ρ t j) 0 := by
  intro ρ i j
  cases J:o j with
  | none =>
    have lim := dual_scale_const_limit _ (Q*M) (S.shrN i)
    have Z : RealConverges (fun t=>realAbs (dot (W t j) (Z t i))*θ t i) 0 := by
      apply scaled_bound_limit_zero _ _ lim
      · exact fun t=>mul_nonneg (realAbs_bounds _).1 (le_of_lt (S.tp t i))
      · intro t
        have hi := free t j J
        have c := coarse t i j
        have qq := mul_nonneg (mul_nonneg Q0 (le_of_lt (S.sp t))) (S.n0 t i)
        have D := mul_le_mul_of_nonneg_left hi qq
        have L := nonnegative_finSum_term_le (θ t) (fun k=>le_of_lt (S.tp t k)) i
        rw [S.tm] at L
        have U := mul_le_mul_of_nonneg_left L (realAbs_bounds (dot (W t j) (Z t i))).1
        grind only
    simpa only [ρ,J,show ∀ x:R,x/1=x by intro x;grind only] using Z
  | some u =>
    let E := fun t=>s t*dot (W t j) (Z t i)
    have Eabs t : realAbs (E t)=s t*realAbs (dot (W t j) (Z t i)) :=
      site_abs_mul_nonnegative _ _ (le_of_lt (S.sp t))
    have zero := owned_group_entry_limit g s α θ N w lam L P D S u i E Q G Q0 G0
      (fun _ t=>by
        have C:=coarse t i j
        rw [owned t j u J] at C
        rw [Eabs]
        have M:=mul_le_mul_of_nonneg_left C (le_of_lt (S.sp t))
        grind only)
      (fun h t=>by
        rw [Eabs]
        have C:=mul_le_mul_of_nonneg_left (sharp t i j u J h) (le_of_lt (S.sp t))
        grind only)
    have eq : (fun t=>realAbs (E t)*(θ t i/s t)/(θ t u/s t))=
        (fun t=>realAbs (dot (W t j) (Z t i))*θ t i/ρ t j) := by
      funext t
      rw [Eabs]
      have H := AwgnFieldToolkit.div_mul_cancel (a:=θ t i) (show s t≠0 by have F:=S.sp t;grind only)
      dsimp [ρ]
      rw [J]
      grind only
    rwa [eq] at zero

/-- Raw receiver transfer for any finite number of source groups with
independent profile rates and any finite number of unowned axes. -/
theorem physical_multi_owner_balanced_receiver_limit {n a b d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→Fin a→Fin d→R) (F : Nat→Fin d→R)
    (o : Fin n→Option (Fin a)) (g : Fin a→Fin b) (s : Nat→R)
    (α θ N : Nat→Fin a→R) (w lam L P : Nat→Fin b→R) (D : Nat→Fin b→Fin b→R)
    (S : OwnerScaleFamily g s α θ N w lam L P D)
    (Nw : Nat→Fin n→R) (H Q G M K C B : R)
    (H0 : 0≤H) (Q0 : 0≤Q) (G0 : 0≤G) (M0 : 0≤M) (C0 : 0≤C) (B0 : 0≤B)
    (Nw0 : ∀ t i,0≤Nw t i)
    (owned : ∀ t i j,o i=some j→Nw t i=N t j)
    (free : ∀ t i,o i=none→Nw t i≤M)
    (coarse : ∀ t i j,realAbs (axisDefect (W t) i j)≤H*(s t*s t)*Nw t i*Nw t j)
    (sharp : ∀ t i j u v,o i=some u→o j=some v→g u≠g v→
      realAbs (axisDefect (W t) i j)*(α t u*α t v)≤G*(s t*s t)*D t (g u) (g v))
    (force : ∀ t i j,realAbs (dot (W t j) (Z t i))≤Q*s t*Nw t j*N t i)
    (forceSharp : ∀ t i j u,o j=some u→g u≠g i→
      realAbs (dot (W t j) (Z t i))*(α t u*α t i)≤C*s t*D t (g u) (g i))
    (cap : ∀ t i,dot (Z t i) (F t)≤K)
    (ext : ∀ t i j,o i=some j→realAbs (dot (W t i) (F t))≤C*s t*(K-dot (Z t j) (F t)))
    (bd : ∀ t i,o i=none→realAbs (dot (W t i) (F t))≤B)
    (bal : ∀ t,orthogonalResidual (W t) (hw t) (coordinates (Z t) (θ t))=(fun _=>0)) :
    RealConverges (fun t=>dot (coordinates (Z t) (θ t)) (F t)) 0 :=
  scaled_centroid_raw_receiver_from_entry_limits W hw Z F θ s o K C B S.sp S.tp S.tm C0 B0 cap ext bd
    (physical_multi_owner_gram_vanish W o g s α θ N w lam L P D S Nw H G M H0 G0 M0 Nw0 owned free coarse sharp)
    (physical_multi_owner_forcing_vanish W Z o g s α θ N w lam L P D S Nw Q C M Q0 C0 Nw0 owned free force forceSharp)
    bal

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
