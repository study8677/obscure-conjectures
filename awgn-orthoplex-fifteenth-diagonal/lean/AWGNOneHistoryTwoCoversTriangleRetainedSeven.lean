import AWGNPreparedMergeRetainedCoverFullSpan
import AWGNPhysicalFlatHistoryGroup
import AWGNGenericTripleFlatSupport
import AWGNHeightEightWitnessUnbase
import AWGNPreparedSingleMergeNoGuardsSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt mul_pos)

set_option maxHeartbeats 26000000 in
theorem one_history_two_covers_triangle_retained_full_span {m n a b c e f lv : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin (a+1)→CentroidBlock m} {B : Fin (b+1)→CentroidBlock m} {C : Fin (c+1)→CentroidBlock m}
    {E : Fin e→Fin (n+7)→R}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (σ : Nat→Nat) (ss : StrictSteps σ) (PA : HistoricalCompactOn L W0 ω v σ)
    (pB : SimplexCompactCovering W W0 Z o (fun D=>D∈base) B s K S v id)
    (p : SimplexCompactCovering W W0 Z o (fun D=>D∈base) C s K S v id)
    (zA : PA.weight=0) (zB : pB.weight=0) (zC : p.weight=0)
    (ag : ∀ a,A a∈base) (bg : ∀ b,B b∈base) (cg : ∀ c,C c∈base)
    (ai : Function.Injective A) (bi : Function.Injective B) (ci : Function.Injective C)
    (ab : ∀ i j,A i≠B j) (ac : ∀ i j,A i≠C j) (bc : ∀ i j,B i≠C j)
    (r : Fin 2→R) (rp : ∀ i,0<r i)
    (dep : coordinates (Fin.cases pB.val (fun _ : Fin 1=>p.val)) r=(fun j=> -(PA.val j)))
    (D : Fin (lv+1)→CentroidBlock m) (dg : ∀ i,D i∈base)
    (da : ∀ i j,D i≠A j) (db : ∀ i j,D i≠B j) (dc : ∀ i j,D i≠C j)
    (dz : ∀ i,ω (D i)=0) (l : Fin (lv+1)→R) (lp : ∀ i,0<l i)
    (lc : coordinates (fun i=>v (D i)) l=(fun _=>0))
    (pD : SimplexCompactCovering W W0 Z o (fun D=>D∈base) D s K S v id)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F) (fd : ∀ i j,F i≠D j)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fc : ∀ i j,F i≠C j)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ a j,RealConverges (fun t=>Z t (F a) j) (y a j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (dim : 2+((e+b)+c)+lv=7) :
    let T := joinVectors (joinVectors E (fun i : Fin b=>v (B i.succ))) (fun i : Fin c=>v (C i.succ))
    let J := joinVectors (Fin.cases pB.val (fun _ : Fin 1=>p.val)) T
    CoordinateIndependent J → (∀ i j,dot (W0 i) (J j)=0) → (∀ i j,dot (J i) (y j)=0) →
    (jt : ∀ i (u : Fin lv),dot (J i) (v (D u.succ))=0) →
    (jp : ∀ i,dot (J i) pD.val=0) →
    CoordinateIndependent (fun u : Fin lv=>v (D u.succ)) →
    (∀ i (u : Fin lv),dot (W0 i) (v (D u.succ))=0) →
    (∀ (u : Fin lv) i,dot (v (D u.succ)) (y i)=0) →
    (∀ u : Fin lv,dot (v (D u.succ)) pD.val=0) →
    let τ := fun t=>L.σ (σ t)
    let ts := strict_steps_compose_sequences L.σ σ L.ss ss
    let Wp := fun t=>W (τ t)
    let Zp := fun t=>Z (τ t)
    let sp' := fun t=>s (τ t)
    let frp := physical_mixed_frame_along_strict_steps Z W o (fun D=>D∈base) s K H Q S G τ ts fr
    let P := p.rebase τ ts
    let P' := pB.rebase τ ts
    CenteredSimplexPhysicalRates Wp W0 Zp o (fun D=>D∈base) B sp' K H Q S G frp v P' →
    CenteredSimplexPhysicalRates Wp W0 Zp o (fun D=>D∈base) C sp' K H Q S G frp v P →
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z F (2+f)) := by
  classical
  intro T J ji jw jy jt jp ti tw ty tc τ ts Wp Zp sp' frp P P' rateB rate
  let La := PA.toFlatMacro ss zA
  let Lb := PhysicalFlatCenteredGroup.ofCovering P' rateB zB bg bi K0
  let Pc := PhysicalFlatCenteredGroup.ofCovering P rate zC cg ci K0
  let M := entryJoin3 A B C
  let ar : Fin 3→Nat := Fin.cases a (Fin.cases b (fun _ : Fin 1=>c))
  let arC : (i : Fin 3)→Fin (ar i+1)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (ar i+1)→CentroidBlock m) A (Fin.cases B (fun _=>C))
  have sz (k : Fin 3) : ar k+1=genericTripleSize (a+1) (b+1) (c+1) k := by
    rcases (by decide : ∀ k : Fin 3,k=0 ∨ k=1 ∨ k=2) k with rfl|rfl|rfl <;> rfl
  let idx (k : Fin 3) (i : Fin (ar k+1)) := genericTripleIndex (a+1) (b+1) (c+1) k (Fin.cast (sz k) i)
  have cov i : ∃ k j,idx k j=i := by
    obtain ⟨k,j,hj⟩ := genericTripleIndex_cover (a+1) (b+1) (c+1) i
    refine ⟨k,Fin.cast (sz k).symm j,?_⟩
    change genericTripleIndex (a+1) (b+1) (c+1) k (Fin.cast (sz k) (Fin.cast (sz k).symm j))=i
    rwa [show Fin.cast (sz k) (Fin.cast (sz k).symm j)=j from Fin.ext rfl]
  have inj k : Function.Injective (idx k) := fun _ _ e=>
    Fin.ext (congrArg (fun q : Fin (genericTripleSize (a+1) (b+1) (c+1) k)=>q.val) (genericTripleIndex_inj (a+1) (b+1) (c+1) k e))
  have dis k l (ne : k≠l) i j : idx k i≠idx l j :=
    genericTripleIndex_disjoint (a+1) (b+1) (c+1) k l ne _ _
  let group i := Classical.choose (cov i)
  let slot i := Classical.choose (Classical.choose_spec (cov i))
  have idx_back i : idx (group i) (slot i)=i := Classical.choose_spec (Classical.choose_spec (cov i))
  have group_back k j : group (idx k j)=k := by
    apply Classical.byContradiction
    intro no
    exact dis _ _ no _ _ (idx_back (idx k j))
  have at_ix k : ∀ j,M (idx k j)=arC k j := by
    rcases (by decide : ∀ k : Fin 3,k=0 ∨ k=1 ∨ k=2) k with rfl|rfl|rfl
    · exact fun j=>entryJoin3_left A B C j
    · exact fun j=>entryJoin3_middle A B C j
    · exact fun j=>entryJoin3_right A B C j
  let grp : ∀ k,PhysicalFlatMacroGroup Wp Zp o (fun D=>D∈base) (arC k) sp' K H Q S G frp :=
    Fin.cases (motive:=fun k=>PhysicalFlatMacroGroup Wp Zp o (fun D=>D∈base) (arC k) sp' K H Q S G frp) La
      (Fin.cases Lb.toMacro (fun _=>Pc.toMacro))
  let prep : ∀ k,PreparedBlockCrossBudget Wp Zp o (fun D=>D∈base) sp' K S (arC k) (fun t=>(grp k).α t) :=
    Fin.cases (motive:=fun k=>PreparedBlockCrossBudget Wp Zp o (fun D=>D∈base) sp' K S (arC k) (fun t=>(grp k).α t))
      PA.block (Fin.cases (P'.asPrepared (fun t=>sp (τ t))) (fun _=>P.asPrepared (fun t=>sp (τ t))))
  have all (k : Fin 3) : k=0 ∨ k=1 ∨ k=2 := (by decide : ∀ k : Fin 3,k=0 ∨ k=1 ∨ k=2) k
  have mem k : ∀ a,arC k a∈base := by rcases all k with rfl|rfl|rfl <;> assumption
  have sep k l (ne : k≠l) : ∀ i j,arC k i≠arC l j := by
    rcases all k with rfl|rfl|rfl <;> rcases all l with rfl|rfl|rfl
    all_goals try exact (ne rfl).elim
    · exact ab
    · exact ac
    · exact fun i j=>Ne.symm (ab j i)
    · exact bc
    · exact fun i j=>Ne.symm (ac j i)
    · exact fun i j=>Ne.symm (bc j i)
  have pos k : Function.Injective (arC k) := by rcases all k with rfl|rfl|rfl <;> assumption
  have mg u : M u∈base := by obtain ⟨k,j,rfl⟩ := cov u;rw [at_ix];exact mem k j
  have mi : Function.Injective M := by
    intro u w eq
    obtain ⟨k,i,rfl⟩ := cov u
    obtain ⟨l,j,rfl⟩ := cov w
    rw [at_ix,at_ix] at eq
    by_cases h : k=l
    · subst l;congr 1;exact pos k eq
    · exact (sep k l h i j eq).elim
  have fm u a : F u≠M a := by
    obtain ⟨k,j,rfl⟩ := cov a
    rw [at_ix]
    rcases all k with rfl|rfl|rfl
    · exact fa u j
    · exact fb u j
    · exact fc u j
  have own k t : (grp k).own t=orthogonalResidual (fun i=>Wp t ((prep k).p i))
      ((prep k).hp t) (coordinates (fun i=>Zp t (arC k i)) ((grp k).α t)) := by
    rcases all k with rfl|rfl|rfl <;> rfl
  have rel k l (ne : k≠l) :
      RelativeScoreTail (fun t=>dot (coordinates (fun j=>Zp t (arC k j)) ((grp k).α t))
        (coordinates (fun j=>Zp t (arC l j)) ((grp l).α t))) (fun t=>dot ((grp k).own t) ((grp l).own t)) K := by
    simpa only [own] using two_prepared_blocks_relative_score Wp Zp o (fun D=>D∈base) sp' (fun t=>sp (τ t)) K S
       (arC k) (arC l) (mem l) (fun j i=>Ne.symm (sep k l ne i j))
      (fun t=>(grp k).α t) (fun t=>(grp l).α t)
      (fun t j=>le_of_lt ((grp l).ap t j)) ((grp l).am) (prep k) (prep l)
  let V := fun t i=>orthogonalResidual (Wp t) (frp.2.2.2.2.2.2.2.1 t) (Zp t (M i))
  let cA t i := L.Cal (σ t) i
  let cB t (j : Fin b) (i : Fin (b+1)) := if i=j.succ then compactSiteWeight (fun _ : Fin 1=>Zp t (B i)) 0 else 0
  let cC t (j : Fin c) (i : Fin (c+1)) := if i=j.succ then compactSiteWeight (fun _ : Fin 1=>Zp t (C i)) 0 else 0
  let Cal : Nat→Fin ((e+b)+c)→Fin (((a+1)+(b+1))+(c+1))→R := fun t=>Fin.addCases
    (Fin.addCases (fun i=>entryJoin3 (cA t i) (fun _ : Fin (b+1)=>0) (fun _ : Fin (c+1)=>0))
      (fun i=>entryJoin3 (fun _ : Fin (a+1)=>0) (cB t i) (fun _ : Fin (c+1)=>0)))
    (fun i=>entryJoin3 (fun _ : Fin (a+1)=>0) (fun _ : Fin (b+1)=>0) (cC t i))
  have cBl i j : RealConverges (fun t=>coordinates (fun a=>orthogonalResidual (Wp t) (frp.2.2.2.2.2.2.2.1 t)
      (Zp t (B a))) (cB t i) j) (v (B i.succ) j) := by
    have eq t : coordinates (fun a=>orthogonalResidual (Wp t) (frp.2.2.2.2.2.2.2.1 t) (Zp t (B a))) (cB t i) j=
        compactSiteWeight (fun _ : Fin 1=>Zp t (B i.succ)) 0*
        orthogonalResidual (Wp t) (frp.2.2.2.2.2.2.2.1 t) (Zp t (B i.succ)) j := by
      unfold coordinates
      have e : (fun a=>cB t i a*orthogonalResidual (Wp t) (frp.2.2.2.2.2.2.2.1 t) (Zp t (B a)) j)=
          (fun a=>if a=i.succ then compactSiteWeight (fun _ : Fin 1=>Zp t (B a)) 0*
            orthogonalResidual (Wp t) (frp.2.2.2.2.2.2.2.1 t) (Zp t (B a)) j else 0) := by
        funext a; by_cases h:a=i.succ <;> simp only [cB,h,ite_true,ite_false,AwgnFieldToolkit.zero_mul]
      rw [e,AwgnFieldProjection.finSum_single]
    simpa only [eq] using rateB.rawScaledL i.succ j
  have cCl i j : RealConverges (fun t=>coordinates (fun a=>orthogonalResidual (Wp t) (frp.2.2.2.2.2.2.2.1 t)
      (Zp t (C a))) (cC t i) j) (v (C i.succ) j) := by
    have eq t : coordinates (fun a=>orthogonalResidual (Wp t) (frp.2.2.2.2.2.2.2.1 t) (Zp t (C a))) (cC t i) j=
        compactSiteWeight (fun _ : Fin 1=>Zp t (C i.succ)) 0*
        orthogonalResidual (Wp t) (frp.2.2.2.2.2.2.2.1 t) (Zp t (C i.succ)) j := by
      unfold coordinates
      have e : (fun a=>cC t i a*orthogonalResidual (Wp t) (frp.2.2.2.2.2.2.2.1 t) (Zp t (C a)) j)=
          (fun a=>if a=i.succ then compactSiteWeight (fun _ : Fin 1=>Zp t (C a)) 0*
            orthogonalResidual (Wp t) (frp.2.2.2.2.2.2.2.1 t) (Zp t (C a)) j else 0) := by
        funext a; by_cases h:a=i.succ <;> simp only [cC,h,ite_true,ite_false,AwgnFieldToolkit.zero_mul]
      rw [e,AwgnFieldProjection.finSum_single]
    simpa only [eq] using rate.rawScaledL i.succ j
  have vec t k : (fun i=>V t (genericTripleIndex (a+1) (b+1) (c+1) k i))=
      fun i=>orthogonalResidual (Wp t) (frp.2.2.2.2.2.2.2.1 t)
        (Zp t (arC k (Fin.cast (sz k).symm i))) := by
    funext i
    have h := at_ix k (Fin.cast (sz k).symm i)
    change M (genericTripleIndex (a+1) (b+1) (c+1) k (Fin.cast (sz k) (Fin.cast (sz k).symm i)))=_ at h
    rw [show Fin.cast (sz k) (Fin.cast (sz k).symm i)=i from Fin.ext rfl] at h
    simp only [V,h]
  have v0 t : (fun i=>V t (genericTripleIndex (a+1) (b+1) (c+1) 0 i))=
      fun i=>orthogonalResidual (Wp t) (frp.2.2.2.2.2.2.2.1 t) (Zp t (A i)) := vec t 0
  have v1 t : (fun i=>V t (genericTripleIndex (a+1) (b+1) (c+1) 1 i))=
      fun i=>orthogonalResidual (Wp t) (frp.2.2.2.2.2.2.2.1 t) (Zp t (B i)) := vec t 1
  have v2 t : (fun i=>V t (genericTripleIndex (a+1) (b+1) (c+1) 2 i))=
      fun i=>orthogonalResidual (Wp t) (frp.2.2.2.2.2.2.2.1 t) (Zp t (C i)) := vec t 2
  have zeroC {k : Nat} (V : Fin k→Fin (n+7)→R) j : coordinates V (fun _=>0) j=0 := by
    simp only [coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero]
  have coordA t (u : Fin (a+1)→R) j :
      coordinates (V t) (entryJoin3 u (fun _ : Fin (b+1)=>0) (fun _ : Fin (c+1)=>0)) j=
        coordinates (fun i=>orthogonalResidual (Wp t) (frp.2.2.2.2.2.2.2.1 t) (Zp t (A i))) u j := by
    rw [generic_triple_coordinates_partition]
    change coordinates (fun i : Fin (a+1)=>V t (genericTripleIndex (a+1) (b+1) (c+1) 0 i)) u j + coordinates (fun i : Fin (b+1)=>V t (genericTripleIndex (a+1) (b+1) (c+1) 1 i)) (fun _=>0) j + coordinates (fun i : Fin (c+1)=>V t (genericTripleIndex (a+1) (b+1) (c+1) 2 i)) (fun _=>0) j = _
    rw [zeroC (fun i : Fin (b+1)=>V t (genericTripleIndex (a+1) (b+1) (c+1) 1 i)) j,zeroC (fun i : Fin (c+1)=>V t (genericTripleIndex (a+1) (b+1) (c+1) 2 i)) j]
    simp only [AwgnFieldToolkit.add_zero]
    exact congrArg (fun z=>coordinates z u j) (v0 t)
  have coordB t (u : Fin (b+1)→R) j :
      coordinates (V t) (entryJoin3 (fun _ : Fin (a+1)=>0) u (fun _ : Fin (c+1)=>0)) j=
        coordinates (fun i=>orthogonalResidual (Wp t) (frp.2.2.2.2.2.2.2.1 t) (Zp t (B i))) u j := by
    rw [generic_triple_coordinates_partition]
    change coordinates (fun i : Fin (a+1)=>V t (genericTripleIndex (a+1) (b+1) (c+1) 0 i)) (fun _=>0) j + coordinates (fun i : Fin (b+1)=>V t (genericTripleIndex (a+1) (b+1) (c+1) 1 i)) u j + coordinates (fun i : Fin (c+1)=>V t (genericTripleIndex (a+1) (b+1) (c+1) 2 i)) (fun _=>0) j = _
    rw [zeroC (fun i : Fin (a+1)=>V t (genericTripleIndex (a+1) (b+1) (c+1) 0 i)) j,zeroC (fun i : Fin (c+1)=>V t (genericTripleIndex (a+1) (b+1) (c+1) 2 i)) j]
    simp only [AwgnFieldToolkit.add_zero,AwgnFieldToolkit.zero_add]
    exact congrArg (fun z=>coordinates z u j) (v1 t)
  have coordC t (u : Fin (c+1)→R) j :
      coordinates (V t) (entryJoin3 (fun _ : Fin (a+1)=>0) (fun _ : Fin (b+1)=>0) u) j=
        coordinates (fun i=>orthogonalResidual (Wp t) (frp.2.2.2.2.2.2.2.1 t) (Zp t (C i))) u j := by
    rw [generic_triple_coordinates_partition]
    change coordinates (fun i : Fin (a+1)=>V t (genericTripleIndex (a+1) (b+1) (c+1) 0 i)) (fun _=>0) j + coordinates (fun i : Fin (b+1)=>V t (genericTripleIndex (a+1) (b+1) (c+1) 1 i)) (fun _=>0) j + coordinates (fun i : Fin (c+1)=>V t (genericTripleIndex (a+1) (b+1) (c+1) 2 i)) u j = _
    rw [zeroC (fun i : Fin (a+1)=>V t (genericTripleIndex (a+1) (b+1) (c+1) 0 i)) j,zeroC (fun i : Fin (b+1)=>V t (genericTripleIndex (a+1) (b+1) (c+1) 1 i)) j]
    simp only [AwgnFieldToolkit.add_zero,AwgnFieldToolkit.zero_add]
    exact congrArg (fun z=>coordinates z u j) (v2 t)
  have calL i j : RealConverges (fun t=>coordinates (V t) (Cal t i) j) (T i j) := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>coordinates (V t) (Cal t i) j) (T i j)) ?_ ?_ i
    · intro i
      refine Fin.addCases (motive:=fun i=>RealConverges
        (fun t=>coordinates (V t) (Cal t (Fin.castAdd c i)) j) (T (Fin.castAdd c i) j)) ?_ ?_ i
      · intro i
        have q t : coordinates (V t) (Cal t (Fin.castAdd c (Fin.castAdd b i))) j=
            coordinates (fun a=>orthogonalResidual (Wp t) (frp.2.2.2.2.2.2.2.1 t) (Zp t (A a))) (cA t i) j := by
          simp only [Cal,Fin.addCases_left]
          exact coordA t _ j
        have h := limit_along_strict_steps _ _ (L.cL i j) σ ss
        simpa only [q,T,joinVectors,Fin.addCases_left,Wp,Zp,frp,τ,cA] using h
      · intro i
        have q t : coordinates (V t) (Cal t (Fin.castAdd c (Fin.natAdd e i))) j=
            coordinates (fun a=>orthogonalResidual (Wp t) (frp.2.2.2.2.2.2.2.1 t) (Zp t (B a))) (cB t i) j := by
          simp only [Cal,Fin.addCases_left,Fin.addCases_right]
          exact coordB t _ j
        simpa only [q,T,joinVectors,Fin.addCases_left,Fin.addCases_right] using cBl i j
    · intro i
      have q t : coordinates (V t) (Cal t (Fin.natAdd (e+b) i)) j=
          coordinates (fun a=>orthogonalResidual (Wp t) (frp.2.2.2.2.2.2.2.1 t) (Zp t (C a))) (cC t i) j := by
        simp only [Cal,Fin.addCases_right]
        exact coordC t _ j
      simpa only [q,T,joinVectors,Fin.addCases_right] using cCl i j
  let Bd (f : Nat→R) : Prop := ∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (f t)≤M
  have zd (g : Nat→R) (gp : ∀ t,0<g t) : Bd (fun t=>(0:R)/g t) := by
    refine ⟨0,AwgnFieldToolkit.le_refl,0,fun t _=>?_⟩
    have d := AwgnFieldToolkit.div_mul_cancel (a:=(0:R)) (show g t≠0 from by have h:=gp t;grind only)
    have z : (0:R)/g t=0 := by grind only
    change realAbs ((0:R)/g t)≤0
    rw [z]
    unfold realAbs
    split <;> grind only
  have zBnd k i : Bd (fun t=>(0:R)/((grp k).w t*(grp k).α t i)) :=
    zd _ (fun t=>mul_pos ((grp k).wp t) ((grp k).ap t i))
  have bBnd i j : Bd (fun t=>cB t i j/(Lb.w t*Lb.α t j)) := by
    by_cases h:j=i.succ
    · subst j
      rw [show (fun t=>cB t i i.succ/(Lb.w t*Lb.α t i.succ))=(fun t=>compactSiteWeight (fun _ : Fin 1=>Zp t (B i.succ)) 0/(Lb.w t*Lb.α t i.succ)) by funext; simp only [cB,ite_true]]
      exact Lb.rawBound i.succ
    · simpa only [cB,h,ite_false] using zd _ (fun t=>mul_pos (Lb.wp t) (Lb.ap t j))
  have cBnd i j : Bd (fun t=>cC t i j/(Pc.w t*Pc.α t j)) := by
    by_cases h:j=i.succ
    · subst j
      rw [show (fun t=>cC t i i.succ/(Pc.w t*Pc.α t i.succ))=(fun t=>compactSiteWeight (fun _ : Fin 1=>Zp t (C i.succ)) 0/(Pc.w t*Pc.α t i.succ)) by funext; simp only [cC,ite_true]]
      exact Pc.rawBound i.succ
    · simpa only [cC,h,ite_false] using zd _ (fun t=>mul_pos (Pc.wp t) (Pc.ap t j))
  have x0 (i : Fin (a+1)) : idx 0 i=Fin.castAdd (c+1) (Fin.castAdd (b+1) i) := rfl
  have x1 (i : Fin (b+1)) : idx 1 i=Fin.castAdd (c+1) (Fin.natAdd (a+1) i) := rfl
  have x2 (i : Fin (c+1)) : idx 2 i=Fin.natAdd ((a+1)+(b+1)) i := rfl
  have at0 (A : Fin (a+1)→R) (B : Fin (b+1)→R) (C : Fin (c+1)→R) (i : Fin (a+1)) :
      entryJoin3 A B C (idx 0 i)=A i := by rw [x0,entryJoin3_left]
  have at1 (A : Fin (a+1)→R) (B : Fin (b+1)→R) (C : Fin (c+1)→R) (i : Fin (b+1)) :
      entryJoin3 A B C (idx 1 i)=B i := by rw [x1,entryJoin3_middle]
  have at2 (A : Fin (a+1)→R) (B : Fin (b+1)→R) (C : Fin (c+1)→R) (i : Fin (c+1)) :
      entryJoin3 A B C (idx 2 i)=C i := by rw [x2,entryJoin3_right]
  have bd r k i : Bd (fun t=>Cal t r (idx k i)/((grp k).w t*(grp k).α t i)) := by
    revert i
    rcases all k with rfl|rfl|rfl
    · intro i
      refine Fin.addCases (motive:=fun r=>Bd (fun t=>Cal t r (idx 0 i)/((grp 0).w t*(grp 0).α t i))) ?_ ?_ r
      · intro j
        refine Fin.addCases (motive:=fun j=>Bd (fun t=>Cal t (Fin.castAdd c j) (idx 0 i)/((grp 0).w t*(grp 0).α t i))) ?_ ?_ j
        · intro j
          have eq : (fun t=>Cal t (Fin.castAdd c (Fin.castAdd b j)) (idx 0 i)/((grp 0).w t*(grp 0).α t i))=
              (fun t=>(cA t j i)/((grp 0).w t*(grp 0).α t i)) := by
            funext t
            simp only [Cal,Fin.addCases_left]
            exact congrArg (fun x : R=>x/((grp 0).w t*(grp 0).α t i)) (at0 (cA t j) (fun _ : Fin (b+1)=>0) (fun _ : Fin (c+1)=>0) i)
          rw [eq]
          exact (PA.flatRoom ss zA).2 j i
        · intro j
          have eq : (fun t=>Cal t (Fin.castAdd c (Fin.natAdd e j)) (idx 0 i)/((grp 0).w t*(grp 0).α t i))=
              (fun t=>(0)/((grp 0).w t*(grp 0).α t i)) := by
            funext t
            simp only [Cal,Fin.addCases_left,Fin.addCases_right]
            exact congrArg (fun x : R=>x/((grp 0).w t*(grp 0).α t i)) (at0 (fun _ : Fin (a+1)=>0) (cB t j) (fun _ : Fin (c+1)=>0) i)
          rw [eq]
          exact zBnd 0 i
      · intro j
        have eq : (fun t=>Cal t (Fin.natAdd (e+b) j) (idx 0 i)/((grp 0).w t*(grp 0).α t i))=
            (fun t=>(0)/((grp 0).w t*(grp 0).α t i)) := by
          funext t
          simp only [Cal,Fin.addCases_right]
          exact congrArg (fun x : R=>x/((grp 0).w t*(grp 0).α t i)) (at0 (fun _ : Fin (a+1)=>0) (fun _ : Fin (b+1)=>0) (cC t j) i)
        rw [eq]
        exact zBnd 0 i
    · intro i
      refine Fin.addCases (motive:=fun r=>Bd (fun t=>Cal t r (idx 1 i)/((grp 1).w t*(grp 1).α t i))) ?_ ?_ r
      · intro j
        refine Fin.addCases (motive:=fun j=>Bd (fun t=>Cal t (Fin.castAdd c j) (idx 1 i)/((grp 1).w t*(grp 1).α t i))) ?_ ?_ j
        · intro j
          have eq : (fun t=>Cal t (Fin.castAdd c (Fin.castAdd b j)) (idx 1 i)/((grp 1).w t*(grp 1).α t i))=
              (fun t=>(0)/((grp 1).w t*(grp 1).α t i)) := by
            funext t
            simp only [Cal,Fin.addCases_left]
            exact congrArg (fun x : R=>x/((grp 1).w t*(grp 1).α t i)) (at1 (cA t j) (fun _ : Fin (b+1)=>0) (fun _ : Fin (c+1)=>0) i)
          rw [eq]
          exact zBnd 1 i
        · intro j
          have eq : (fun t=>Cal t (Fin.castAdd c (Fin.natAdd e j)) (idx 1 i)/((grp 1).w t*(grp 1).α t i))=
              (fun t=>(cB t j i)/((grp 1).w t*(grp 1).α t i)) := by
            funext t
            simp only [Cal,Fin.addCases_left,Fin.addCases_right]
            exact congrArg (fun x : R=>x/((grp 1).w t*(grp 1).α t i)) (at1 (fun _ : Fin (a+1)=>0) (cB t j) (fun _ : Fin (c+1)=>0) i)
          rw [eq]
          exact bBnd j i
      · intro j
        have eq : (fun t=>Cal t (Fin.natAdd (e+b) j) (idx 1 i)/((grp 1).w t*(grp 1).α t i))=
            (fun t=>(0)/((grp 1).w t*(grp 1).α t i)) := by
          funext t
          simp only [Cal,Fin.addCases_right]
          exact congrArg (fun x : R=>x/((grp 1).w t*(grp 1).α t i)) (at1 (fun _ : Fin (a+1)=>0) (fun _ : Fin (b+1)=>0) (cC t j) i)
        rw [eq]
        exact zBnd 1 i
    · intro i
      refine Fin.addCases (motive:=fun r=>Bd (fun t=>Cal t r (idx 2 i)/((grp 2).w t*(grp 2).α t i))) ?_ ?_ r
      · intro j
        refine Fin.addCases (motive:=fun j=>Bd (fun t=>Cal t (Fin.castAdd c j) (idx 2 i)/((grp 2).w t*(grp 2).α t i))) ?_ ?_ j
        · intro j
          have eq : (fun t=>Cal t (Fin.castAdd c (Fin.castAdd b j)) (idx 2 i)/((grp 2).w t*(grp 2).α t i))=
              (fun t=>(0)/((grp 2).w t*(grp 2).α t i)) := by
            funext t
            simp only [Cal,Fin.addCases_left]
            exact congrArg (fun x : R=>x/((grp 2).w t*(grp 2).α t i)) (at2 (cA t j) (fun _ : Fin (b+1)=>0) (fun _ : Fin (c+1)=>0) i)
          rw [eq]
          exact zBnd 2 i
        · intro j
          have eq : (fun t=>Cal t (Fin.castAdd c (Fin.natAdd e j)) (idx 2 i)/((grp 2).w t*(grp 2).α t i))=
              (fun t=>(0)/((grp 2).w t*(grp 2).α t i)) := by
            funext t
            simp only [Cal,Fin.addCases_left,Fin.addCases_right]
            exact congrArg (fun x : R=>x/((grp 2).w t*(grp 2).α t i)) (at2 (fun _ : Fin (a+1)=>0) (cB t j) (fun _ : Fin (c+1)=>0) i)
          rw [eq]
          exact zBnd 2 i
      · intro j
        have eq : (fun t=>Cal t (Fin.natAdd (e+b) j) (idx 2 i)/((grp 2).w t*(grp 2).α t i))=
            (fun t=>(cC t j i)/((grp 2).w t*(grp 2).α t i)) := by
          funext t
          simp only [Cal,Fin.addCases_right]
          exact congrArg (fun x : R=>x/((grp 2).w t*(grp 2).α t i)) (at2 (fun _ : Fin (a+1)=>0) (fun _ : Fin (b+1)=>0) (cC t j) i)
        rw [eq]
        exact cBnd j i
  have heads : (fun i : Fin 2=>(grp i.succ).head)=Fin.cases pB.val (fun _ : Fin 1=>p.val) := by
    funext i
    rcases (by decide : ∀ i : Fin 2,i=0 ∨ i=1) i with rfl|rfl <;> rfl
  have ji' : CoordinateIndependent (joinVectors (fun i : Fin 2=>(grp i.succ).head) T) := by rw [heads];exact ji
  have dep' : coordinates (fun i : Fin 2=>(grp i.succ).head) r=(fun j=> -((grp 0).head j)) := by
    rw [heads];exact dep
  obtain ⟨act⟩ := physical_precalibrated_centered_family_activate_seven frp M (idx 0 0) mg mi (fun t=>sp (τ t))
    ar idx group slot idx_back group_back inj arC at_ix grp T Cal r rp rel calL bd ji' dep'
  rw [heads] at act
  let act' := ActivatedSimplexGuards.unbase (fr:=fr) τ ts act
  let η := act'.σ
  let frη := physical_mixed_frame_along_strict_steps Z W o (fun D=>D∈base) s K H Q S G η act'.ss fr
  have md u a : D u≠M a := by
    obtain ⟨k,j,rfl⟩ := cov a
    rw [at_ix]
    rcases all k with rfl|rfl|rfl
    · exact da u j
    · exact db u j
    · exact dc u j
  obtain ⟨out⟩ := prepared_single_merge_retained_cover_full_span frη ω v F y M mg mi
    D dg md dz l lp lc (pD.rebase η act'.ss) fg fi fm fd
    (fun i j=>limit_along_strict_steps _ _ (yl i j) η act'.ss) J ji jw jy dim jt jp ti tw ty tc
    (fun i j=>limit_along_strict_steps _ _ (WL i j) η act'.ss) (fun t=>sp (η t))
    (fun D h=>limit_along_strict_steps _ _ (iw D h) η act'.ss)
    (fun D h j=>limit_along_strict_steps _ _ (iv D h j) η act'.ss)
    act'.θ act'.tp act'.tm act'.rate act'.probe
  exact ⟨out.unbase act'.ss⟩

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
