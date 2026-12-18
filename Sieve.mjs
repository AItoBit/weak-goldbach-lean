// A reproducible witness generator for the 500 blocks of Richstein s64.
// The numerical certificate is separate from Lean's proof of the checking rule.
import { createHash } from 'node:crypto';
import { writeFileSync, readFileSync } from 'node:fs';
import { deflateRawSync, inflateRawSync } from 'node:zlib';
import { strict as assert } from 'node:assert';
import { mkdirSync } from 'node:fs';
const start=52631500, stop=52632000, size=1000000, limit=5569;
const a=start*size-limit, end=stop*size, top=Math.floor(Math.sqrt(end));
assert(Number.isSafeInteger(end) && top<=20000000 && a>20000000);
const composite=new Uint8Array(top+1);
const small=[];
const odd=new Uint8Array((end-a+1)/2).fill(1);
for(let p=3;p<=top;p+=2) {
  if(composite[p]) continue;
  if(p<=limit) small.push(p);
  for(let j=p*p;j<=top;j+=2*p) composite[j]=1;
  let m=Math.ceil(a/p)*p;
  if(m%2===0) m+=p;
  for(let j=(m-a)/2;j<odd.length;j+=p) odd[j]=0;
}
const verify=process.argv.includes('--verify');
mkdirSync('witnesses',{recursive:true});
const rows=['block,even_count,max_first_prime,sha256_raw_uint16le'];
let highest=0, total=0;
for(let b=start;b<stop;b++) {
  const file='witnesses/'+b+'.deflate';
  const raw=verify?inflateRawSync(readFileSync(file)):Buffer.alloc(size);
  assert.equal(raw.length,size);
  const base=(b*size-a-1)/2;
  let high=0;
  for(let j=0;j<size/2;j++){
    let p;
    if(verify) {
      p=raw.readUInt16LE(2*j);
      assert(p>=3 && p<=limit && p%2===1 && !composite[p]);
    } else {
      for(let k=0;k<small.length;k++){
        if(odd[base+j-((small[k]-1)>>1)]) { p=small[k];break; }
      }
      if(!p) throw Error('missing witness for '+(b*size+2*j));
      raw.writeUInt16LE(p,2*j);
    }
    const q=b*size+2*j-p;
    if(q<b*size-limit || q>=(b+1)*size || odd[(q-a)/2]!==1) throw Error('invalid pair');
    if(p>high) high=p;
  }
  if(!verify) writeFileSync(file,deflateRawSync(raw,{level:1}));
  rows.push([b,size/2,high,createHash('sha256').update(raw).digest('hex')].join(','));
  highest=Math.max(highest,high);
  total+=size/2;
}
const manifest=rows.join('\n')+'\n';
if(verify) assert.equal(readFileSync('blocks.csv','utf8'),manifest);
else writeFileSync('blocks.csv',manifest);
console.log({verify,total,highest,top,blocks:rows.length-1});
