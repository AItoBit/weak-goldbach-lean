import csv,math
from pathlib import Path
ps=[int(row['left_prime']) for row in csv.DictReader(open("gaps.csv"))]
assert len(ps)==308
def factors(n):
    k=2
    while k*k<=n:
        while n%k==0:
            yield k
            n//=k
        k+=1
    if n>1:yield n

lines=[]
done=set()
def certify(p):
    if p in done:return
    done.add(p)
    if p<500:
        lines.append(f"private theorem prime{p} : Nat.Prime {p} := by norm_num")
        return
    fs=list(factors(p-1))
    for f in fs:certify(f)
    a=next(x for x in range(2,p) if pow(x,p-1,p)==1 and all(pow(x,(p-1)//f,p)!=1 for f in fs))
    checks='True.intro'
    for f in reversed(fs):checks=f"⟨prime{f}, by decide +kernel, {checks}⟩"
    lines.append(f"private theorem prime{p} : Nat.Prime {p} :=\n  check_prime {p} {a} {fs} (by decide +kernel) (by decide +kernel)\n    {checks}")

for p in ps:certify(p)
head="""module

public import Lucas

/-! Prime certificates for every left endpoint in gaps.csv.
Regenerate from the numerical list with generate.py. -/

@[expose] public section

namespace GoldbachCertificates

"""
head+='set_option maxRecDepth 8192\n\n'
for i in range(0,len(ps),22):
    group=ps[i:i+22]
    checks="True.intro"
    for p in reversed(group):checks=f"⟨prime{p}, {checks}⟩"
    lines.append(f"def batch{i//22} : List ℕ := {group}\n\nprivate theorem valid{i//22} : PrimeList batch{i//22} :=\n  {checks}")
batches=list(range(14))
lines.append("def anchors : List (List ℕ) := ["+", ".join("batch"+str(i) for i in batches)+"]")
lines.append("""theorem anchor_prime {p : ℕ} (group : List ℕ) (hg : group ∈ anchors)
    (hp : p ∈ group) : p.Prime := by
  simp only [anchors, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with """+" | ".join("rfl" for i in batches)+"\n"+"\n".join(f"  · exact prime_of_mem valid{i} hp" for i in batches))
Path("Anchors.lean").write_text(head+"\n\n".join(lines)+"\n\nend GoldbachCertificates\n",encoding="utf8")
print(len(done),Path("Anchors.lean").stat().st_size)
def prime(x):return x>=2 and list(factors(x))==[x]
def cases(items,indent="  "):
    if len(items)==1:
        n,p=items[0]
        return indent+f"exact ⟨{p}, {n-p}, by norm_num, by norm_num, by omega⟩\n"
    m=len(items)//2
    return indent+f"by_cases h{items[m][0]} : n < {items[m][0]}\n"+''.join(indent+'· '+cases(xs,indent+'  ').lstrip() for xs in (items[:m],items[m:]))
binary=[(n,next(p for p in range(3,n,2) if prime(p) and prime(n-p))) for n in range(202,1001,2)]
text="""module

public import Windows

@[expose] public section

namespace GoldbachCertificates

"""
for i in range(8):
    part=binary[i*50:i*50+50]
    text+=f"""set_option maxHeartbeats 6000000 in
private theorem table{i} (n : ℕ) (he : Even n) (hl : {part[0][0]-1} ≤ n) (hu : n ≤ {part[-1][0]}) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  obtain ⟨k, hk⟩ := he
"""+cases(part)+"\n"
text+="""theorem binary1000 (n : ℕ) (he : Even n) (hl : 4 ≤ n) (hu : n ≤ 1000) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  by_cases h : n ≤ 200
  · exact binary200 n he hl h
"""
for i in range(7):
    text+=f"  by_cases h{i} : n ≤ {300+i*100}\n  · exact table{i} n he (by omega) h{i}\n"
text+="  exact table7 n he (by omega) hu\n\nend GoldbachCertificates\n"
Path("Table.lean").write_text(text,encoding="utf8")
