fn cost(x:u8)->u16 {match x {0..=3=>0,4=>1,5=>5,_=>panic!()}}
fn main(){
 let mut incident=[[0usize;6];25];
 for x in 0..5 {for y in 0..5 {let v=5*x+y;incident[v][0]=x;for m in 0..5 {let b=(y+25-m*x)%5;incident[v][m+1]=5+5*m+b;}}}
 let mut occ=[0u8;30];let mut minima=[u16::MAX;26];let mut witness=[0u32;26];let mut multiplicity=[0u64;26];let mut seen=[0u64;26];let(mut prev,mut score,mut size)=(0u32,0u16,0usize);
 for i in 0u32..(1<<25) {let g=i^(i>>1);if i>0{let v=(g^prev).trailing_zeros() as usize;let add=g&(1<<v)!=0;if add{size+=1;}else{size-=1;}
 for &l in &incident[v] {score-=cost(occ[l]);if add{occ[l]+=1;}else{occ[l]-=1;}score+=cost(occ[l]);}}
 seen[size]+=1;if score<minima[size]{minima[size]=score;witness[size]=g;multiplicity[size]=1;}else if score==minima[size]{multiplicity[size]+=1;}prev=g;
 }
 println!("size,distinct_four_sets,ordered_AP,optimal_count,witness_mask,subsets");for s in 0..26{println!("{},{},{},{},{},{}",s,minima[s],4*minima[s],multiplicity[s],witness[s],seen[s]);}
}