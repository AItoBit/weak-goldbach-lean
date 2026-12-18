// Exhaustive, independent numerical scan, not an input to Lean.
import { writeFileSync } from 'node:fs';
const bound=1_000_000_000;
const composite = new Uint8Array(bound/2);
composite[0]=1;
for(let p=3;p*p<bound;p+=2) {
  if(composite[p>>1]) continue;
  for(let i=(p*p)>>1;i<composite.length;i+=p) composite[i]=1;
}
let last=3;
const gaps=[];
for(let i=2;i<composite.length;i++){
  if(composite[i]) continue;
  const r=2*i+1;
  if(r-last>198) gaps.push([last,r]);
  last=r;
}
if(last+200<bound-1) throw Error('uncovered tail');
let total=0;
const rows=['left_prime,right_prime,first_odd,last_odd,count'];
for(const [p,q] of gaps){
  const first=p+202, end=q+2;
  for(let n=first;n<=end;n+=2){
    let d=n-p, a=3;
    while(a<d && (composite[a>>1]||composite[(d-a)>>1])) a+=2;
    if(a>=d) throw Error(String(n));
    total++;
  }
  rows.push([p,q,first,end,(end-first)/2+1].join(','));
}
console.log({total,intervals:gaps.length,first:gaps[0],max:Math.max(...gaps.map(([p,q])=>q-p))});
writeFileSync('gaps.csv',rows.join('\n')+'\n');
