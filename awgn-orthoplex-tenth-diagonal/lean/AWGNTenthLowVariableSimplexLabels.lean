import AWGNTenthActualVariableSimplexFrame
import AWGNVariableSimplexIndependentTails
import AWGNCodimFiveTallCensus

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent VectorBlock joinVectors)
open AwgnBisection (StrictSteps)

structure TenthLowFamilyLabels {m n f : Nat} (base : List (CentroidBlock m))
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+5)→R) (height : Nat) where
  q : Nat
  a : Nat
  b : Nat
  d : Nat
  k : Fin q→Nat
  multi : 2≤q
  size : a+d+b=5
  height_count : a+b+q=height
  min_count : 2*q+b≤height
  kpos : ∀ i,0<k i
  three_pair : q=3→∀ i,k i=1
  two_tail_count : q=2→∀ i j,i≠j→k i+k j=a
  A : (i : Fin q)→Fin (k i+1)→CentroidBlock m
  am : ∀ i j,A i j∈base
  az : ∀ i j,ω (A i j)=0
  dis : ∀ i j,i≠j→∀ u w,A i u≠A j w
  ai : ∀ i,Function.Injective (A i)
  ao : ∀ i j,i≠j→∀ u w,dot (v (A i u)) (v (A j w))=0
  D : Fin b→CentroidBlock m
  dm : ∀ i,D i∈base
  dz : ∀ i,ω (D i)=0
  da : ∀ i j k,D i≠A j k
  ed : ∀ i j k,dot (v (A i j)) (v (D k))=0
  di : Function.Injective D
  dd : CoordinateIndependent (fun j=>v (D j))
  doff : ∀ i j,i≠j→dot (v (D i)) (v (D j))≤0
  l : (i : Fin q)→Fin (k i+1)→R
  lp : ∀ i j,0<l i j
  lm : ∀ i,finSum (l i)=1
  lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0)
  aff : ∀ i (c : Fin (k i+1)→R),finSum c=0→coordinates (fun j=>v (A i j)) c=(fun _=>0)→∀ j,c j=0
  tail_independent : ∀ i,CoordinateIndependent (fun j : Fin (k i)=>v (A i j.succ))
  pick : Fin a→Sigma (fun i : Fin q=>Fin (k i+1))
  ei : CoordinateIndependent (fun j=>v (A (pick j).1 (pick j).2))
  F : Fin f→CentroidBlock m
  fm : ∀ i,F i∈base
  fp : ∀ i,0<ω (F i)
  fi : Function.Injective F
  fa : ∀ i j k,F i≠A j k
  df : ∀ i j,D i≠F j

set_option maxHeartbeats 12000000 in
theorem tenth_low_multisimplex_labels {m n h f : Nat} (base : List (CentroidBlock m))
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+5)→R)
    (mass : ∀ B∈base,ω B+coordSize (v B)=1)
    (HH FF : List (CentroidBlock m)) (Hn : HH.Nodup) (Fn : FF.Nodup)
    (HS : HH⊆base) (FS : FF⊆base)
    (hz : ∀ i∈HH,ω i=0) (fp : ∀ i∈FF,0<ω i) (len : HH.length=h) (fl : FF.length=f)
    (y : Fin h→Fin 5→R) (u : Fin h→R) (up : ∀ i,0<u i)
    (g : ∀ i j,dot (v (HH.get (Fin.cast len.symm i))) (v (HH.get (Fin.cast len.symm j)))=dot (y i) (y j))
    (nonac : ∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0)
    {L₀ : List (VectorBlock R 5)} {O₀ : OriginData (fun i j=>y i j/u i) L₀} (C₀ : IndexedRank (fun i j=>y i j/u i) O₀)
    (OC : O₀.flatten.Perm (List.finRange h))
    (conn : ∀ D∈L₀,AwgnFieldProjection.ConnectedUnitBlock D) (OO : L₀.Pairwise orthogBlocks)
    (multi : 2≤C₀.singularCount) (small : h≤6) :
    Nonempty (TenthLowFamilyLabels (f:=f) base ω v h) := by
  let b := countSites C₀.regularBlocks
  let S := C₀.singularBlocks
  let q := S.length
  let k := fun i : Fin q=>(S.get i).count-1
  let a := countSites S-q
  let d := 5-(a+b)
  have len0 : countSites L₀=h := by
    have e := OC.length_eq
    rwa [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at e
  have eq : q=C₀.singularCount := C₀.anchor_count.2
  have count : a+b+q=h := by
    have E := C₀.split_cardinalities.1
    have F := C₀.split_cardinalities.2
    change b+countSites C₀.singularTails+C₀.singularCount=countSites L₀ at E
    change b+countSites S=countSites L₀ at F
    dsimp [a]
    omega
  have lb : 2*q≤countSites S := AwgnFieldProjection.count_sites_constant_lower S (AwgnFieldProjection.singular_block_at_least_two C₀)
  have mb : 2*q+b≤h := by
    have HE := C₀.split_cardinalities.2
    change b+countSites S=countSites L₀ at HE
    omega
  have kp i : 0<k i := by
    have E := AwgnFieldProjection.singular_block_at_least_two C₀ _ (S.get_mem i)
    change 2≤(S.get i).count at E
    change 0<(S.get i).count-1
    omega
  have pp (hq : q=3) (i : Fin q) : k i=1 := by
    have HE := C₀.split_cardinalities.2
    change b+countSites S=countSites L₀ at HE
    have C : countSites S=2*S.length := by change countSites S=2*q;omega
    have all := AwgnFieldProjection.count_sites_constant_eq S (AwgnFieldProjection.singular_block_at_least_two C₀) C
    have E := all _ (S.get_mem i)
    change (S.get i).count-1=1
    omega
  have two (hq : q=2) (i j : Fin q) (ne : i≠j) : k i+k j=a := by
    have localSum (A : List (VectorBlock R 5)) (hA : A.length=2)
        (i j : Fin A.length) (ne : i≠j) (spos : ∀ B∈A,0<B.count) :
        ((A.get i).count-1)+((A.get j).count-1)=countSites A-A.length := by
      match A with
      | [X,Y] =>
        have hx := spos X List.mem_cons_self
        have hy := spos Y (List.mem_cons_of_mem _ List.mem_cons_self)
        have H (i j : Fin 2) (ne : i≠j) :
            (([X,Y].get i).count-1)+(([X,Y].get j).count-1)=countSites [X,Y]-([X,Y] : List _).length := by
          have fcases (i : Fin 2) : i=0 ∨ i=1 := by
            have P := i.isLt
            by_cases z : i.val=0
            · exact Or.inl (Fin.ext z)
            · exact Or.inr (Fin.ext (by change i.val=1;omega))
          rcases fcases i with rfl|rfl <;> rcases fcases j with rfl|rfl
          · exact False.elim (ne rfl)
          · change (X.count-1)+(Y.count-1)=X.count+(Y.count+0)-2
            omega
          · change (Y.count-1)+(X.count-1)=X.count+(Y.count+0)-2
            omega
          · exact False.elim (ne rfl)
        exact H i j ne
      | [] => cases hA
      | [_] => cases hA
      | _::_::_::_ => simp only [List.length_cons] at hA; omega
    exact localSum S hq i j ne (fun D hm=>(conn D (C₀.singular_whole_subset hm)).nonempty)
  have size : a+d+b=5 := by dsimp [d];omega
  obtain ⟨D,dm,dz,A,am,az,da,ed,dis,ai,ao,l,lp,lm,lz,aff,tail,di,dd,doff⟩ :=
    actual_singular_family_local_tails_with_regular_five base HH Hn HS len ω v hz mass y u up g nonac
      C₀ OC conn OO (show countSites C₀.regularBlocks=b from rfl)
  have spos (i : Fin q) : 0<(S.get i).count := (conn _ (C₀.singular_whole_subset (S.get_mem i))).nonempty
  obtain ⟨pick,EI⟩ := variable_simplex_independent_tails S spos (fun i j=>v (A i j)) tail ao
  let F := fun i : Fin f=>FF.get (Fin.cast fl.symm i)
  have fm i : F i∈base := FS (FF.get_mem _)
  have fpos i : 0<ω (F i) := fp _ (FF.get_mem _)
  have fd i j k : F i≠A j k := by
    intro E
    have P := fpos i
    rw [E,az] at P
    grind only
  have df i j : D i≠F j := by
    intro E
    have P := fpos j
    rw [←E,dz] at P
    grind only
  have fi : Function.Injective F := by
    intro a b E
    have h := nodup_list_get_inj Fn _ _ E
    exact Fin.ext (congrArg (fun q : Fin FF.length=>q.val) h)
  exact ⟨⟨q,a,b,d,k,by omega,size,count,mb,kp,pp,two,A,am,az,dis,ai,ao,D,dm,dz,da,ed,di,dd,doff,l,lp,lm,lz,aff,tail,
    pick,EI,F,fm,fpos,fi,fd,df⟩⟩

def TenthLowFamilyLabels.dependent {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    (A : TenthLowFamilyLabels (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrame (fun D=>D∈base) Z s K A.A ω v A.l) : Prop :=
  ∃ (z : Nat) (E : Fin z→Fin A.q),Function.Injective E ∧ (∀ i,(P.cov (E i)).pk.weight=0) ∧
    ¬CoordinateIndependent (joinVectors (fun i=>v (A.D i)) (fun i=>(P.cov (E i)).pk.val))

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
