import N1155HighRootTable
import ShellInteger1155
import CutResidual1155

namespace Recovery1155
open IntCap
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

def cachedPhaseRaw (j : Nat) : V :=
  let w := N1155.highTable ((578*j)%1155)
  if j%2=0 then w else ⟨w.x.neg,w.y.neg⟩

def rawCutOf (d e : Nat) (p q r s : I) (box : Nat→I) (cos3 : I) (u : Cut) : Bool :=
  let t := (1155-(d+e)%2)/2+1
  let atPhase := fun i => (d+e)%2+2*i
  let Sc : Int := N1155.seedScale
  let Dsum := iscale Sc (p.sq.add q.sq)
  let Dcoeff := iscale 2 (p.mul q)
  let L := iscale Sc ((s.sub r).sq)
  let U := iscale Sc ((s.add r).sq)
  let J := iscale Sc (r.sq.sub s.sq)
  let G := iscale 2 (r.sq.mul ((⟨Sc,Sc⟩ : I).add cos3))
  let D := fun i=>(Dsum.sub (Dcoeff.mul (box (atPhase i))))
  let poly := fun i => ((D i).mul G).sub (((D i).add J).sq)
  let l := cutL u; let m := cutM u; let k := cutK u; let h := cutH u
  decide (0<p.lo ∧ 0<q.lo ∧ 0≤r.lo ∧ 0≤s.lo ∧ l≤m ∧ m≤k ∧ k≤h ∧ h≤t) &&
  (l==0 || decide ((D (l-1)).hi<L.lo)) &&
  (h==t || decide (U.hi<(D h).lo)) &&
  (m==k || decide (0<(poly m).lo ∧ 0<(poly (k-1)).lo))

def rootCutOK (d e : Nat) (u : Cut) : Bool :=
  let p := cachedPhaseRaw d
  let q := cachedPhaseRaw e
  rawCutOf d e (iscale 2 p.x) (iscale 2 q.x) (iscale 2 p.y) (iscale 2 q.y)
    (fun j=>(cachedPhaseRaw j).x) (cachedPhaseRaw 3).x u

def rootRowOK (d : Nat) (row : List Cut) :=
  decide (row.length=578-d) &&
    row.zipIdx.all (fun ⟨c,i⟩ => rootCutOK d (d+i) c)

theorem rootRowOK_each {d : Nat} {row : List Cut} (ok : rootRowOK d row=true)
    {e : Nat} (de : d≤e) (eh : e≤577) :
    ∃ c, row[e-d]?=some c ∧ rootCutOK d e c=true := by
  obtain ⟨len,good⟩ := Bool.and_eq_true_iff.mp ok
  have L : row.length=578-d := _root_.of_decide_eq_true len
  have B : e-d<row.length := by omega
  let c := row[e-d]
  have Q : row[e-d]?=some c := getElem?_pos row _ B
  have C := List.mk_mem_zipIdx_iff_getElem?.mpr Q
  have value := List.all_eq_true.mp good _ C
  change rootCutOK d (d+(e-d)) c=true at value
  have E : d+(e-d)=e := by omega
  rw [E] at value
  exact ⟨c,Q,value⟩

#print axioms rootRowOK_each
end Recovery1155
