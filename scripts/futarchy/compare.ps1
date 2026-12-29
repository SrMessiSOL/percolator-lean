# PowerShell 7. Run with the path to an existing MetaDAO programs checkout.
param([Parameter(Mandatory)][string]$Programs, [switch]$Oracle)
$ErrorActionPreference = 'Stop'
$rev = '9736d016c3d1ee39560d8aee6a1148769f3e2e3a'
$repo = (Resolve-Path -LiteralPath $Programs).Path
$src = git -C $repo show "${rev}:programs/futarchy/src/state/futarchy_amm.rs"
if ($LASTEXITCODE -ne 0) { throw "Missing the pinned MetaDAO commit $rev" }
$constants = git -C $repo show "${rev}:programs/futarchy/src/lib.rs"
if ($LASTEXITCODE -ne 0) { throw "Missing the pinned fee constants" }
$model = Get-Content -Raw -LiteralPath (Join-Path $PSScriptRoot 'Markets.lean')
$runnerName = if ($Oracle) { 'Oracle.lean.in' } else { 'Compare.lean.in' }
$runner = Get-Content -Raw -LiteralPath (Join-Path $PSScriptRoot $runnerName)
$scratch = Join-Path ([IO.Path]::GetTempPath()) ("percolator-futarchy-" + [guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $scratch | Out-Null
Push-Location -LiteralPath $scratch
try {
if ($Oracle) {
$expected = 3200
$columns = 8
$head = @'
use std::cmp::Ordering;
type Result<T> = std::result::Result<T,()>;
macro_rules! require_eq { ($l:expr,$r:expr)=>{if $l!=$r{return Err(())}}; }
macro_rules! require_neq { ($l:expr,$r:expr)=>{if $l==$r{return Err(())}}; }
macro_rules! require_gt { ($l:expr,$r:expr)=>{if $l<=$r{return Err(())}}; }
macro_rules! require_gte { ($l:expr,$r:expr)=>{if $l<$r{return Err(())}}; }
'@
$tail = @'
fn as_twap(p:&Pool,t:i64)->String{ p.get_twap(t).map(|z|z.to_string()).unwrap_or("-".into()) }
fn main(){
 let mut p=Pool{base_reserves:0,quote_reserves:0,base_protocol_fee_balance:0,quote_protocol_fee_balance:0,oracle:TwapOracle::default()};
 for row in std::fs::read_to_string("cases.txt").unwrap().lines(){
  let v:Vec<u128>=row.split_whitespace().map(|w|w.parse().unwrap()).collect();
  if v[0]==1{p.oracle=TwapOracle::new(v[1] as i64,v[2],v[3],v[4] as u32);}
  let t=v[5] as i64;
  p.base_reserves=v[6] as u64;
  p.quote_reserves=v[7] as u64;
  let changed=p.update_twap(t).unwrap().is_some() as u8;
  let o=p.oracle;
  println!("{} {} {} {} {} {} {} {}",changed,o.created_at_timestamp + o.start_delay_seconds as i64,o.last_updated_timestamp,o.last_observation,o.max_observation_change_per_update,o.aggregator,as_twap(&p,t),as_twap(&p,t+v[8] as i64));
 }
}
'@
$body = $src[268..471] -replace 'AnchorSerialize, AnchorDeserialize, ','' -replace ', AnchorDeserialize, AnchorSerialize, InitSpace','' -replace ', InitSpace',''
@($head) + $constants[43] + $body + @($tail) | Set-Content -LiteralPath .\check.rs -Encoding utf8
$r = [System.Random]::new(310559)
$lines = foreach ($i in 0..99) {
 $created = 1700000000 + $i * 1000
 $initial = @(1000000000000,0,1,'340282366920938463463374607431768211455',2300000000000)[$i % 5]
 $max = @(100000000000,1,'340282366920938463463374607431768211455',1000000000000,9951291)[[int][math]::floor($i/5)%5]
 $delay = @(0,30,60,120,121,360,780,1800)[$i%8]
 $times = @(0,59,60,60,119,120,179,180,180,239,240,300,360,420,480,540,541,599,600,660,720,780,840,900)
 $time = 900
 foreach($k in 1..8){$time += $r.Next(1,1100); $times+=$time}
 $j=0
 foreach ($elapsed in $times) {
  $base = 1000000
  $quote = @(1000000,2000000,4000000,1,1,10,100000000,100000000)[$j%8]
  if ($j -eq 11){$base=0}
  if ($j -eq 12){$quote=0}
  if ($j -ge 16){$base=$r.Next(1,1000000000); $quote=$r.Next(1,1000000000)}
  if ($j -eq 27){$base=1; $quote='18446744073709551615'}
  if ($j -eq 28){$base='18446744073709551615'; $quote=1}
  $tailtime = @(1,37,59,60,119,43200,900000000,12345)[$j % 8]
  @([int]($j -eq 0),$created,$initial,$max,$delay,($created+$elapsed),$base,$quote,$tailtime) -join ' '
  $j++
 }
}
} else {
$expected = 1200
$columns = 13
# Clock/oracle calls and events are outside the swap comparison. The extracted
# Rust source stays in the local scratch directory, subject to its original license.
$head = @'
#![allow(dead_code,unused_variables,private_interfaces)]
type Result<T> = std::result::Result<T,()>;
struct Clock { unix_timestamp:i64 }
impl Clock { fn get()->Result<Self> { Ok(Self{unix_timestamp:0}) } }
#[derive(Clone,Debug,Default)] struct TwapOracle;
impl Pool { fn update_twap(&mut self,_t:i64)->Result<()>{Ok(())} }
macro_rules! require_eq { ($l:expr,$r:expr $(, $err:expr)? $(,)?)=>{assert_eq!($l,$r)}; }
macro_rules! require_neq { ($l:expr,$r:expr $(, $err:expr)? $(,)?)=>{assert_ne!($l,$r)}; }
macro_rules! require_gte { ($l:expr,$r:expr $(, $err:expr)? $(,)?)=>{assert!(($l)>=($r))}; }
macro_rules! msg { ($($t:tt)*)=>{}; }
'@
$tail = @'
fn mk(v:&[u64])->Pool {
 Pool{base_reserves:v[0],quote_reserves:v[1],base_protocol_fee_balance:v[2],quote_protocol_fee_balance:v[3],oracle:TwapOracle}
}
fn main(){
 for row in std::fs::read_to_string("cases.txt").unwrap().lines(){
  let v:Vec<u64>=row.split_whitespace().map(|w|w.parse().unwrap()).collect();
  let mut s=PoolState::Futarchy{spot:mk(&v),pass:mk(&v[4..]),fail:mk(&v[8..])};
  let m=[Market::Spot,Market::Pass,Market::Fail][v[12] as usize];
  let d=[SwapType::Buy,SwapType::Sell][v[13] as usize];
  let out=s.swap(v[14],d,m).unwrap();
  print!("{}",out);
  if let PoolState::Futarchy{spot,pass,fail}=s{
   for p in [spot,pass,fail]{print!(" {} {} {} {}",p.base_reserves,p.quote_reserves,p.base_protocol_fee_balance,p.quote_protocol_fee_balance)}
  }
  println!();
 }
}
'@
$body = $src[15..266] + $src[324..331] + $src[478..589] + @('}') + $src[620..861]
$body = $body -replace 'AnchorSerialize, AnchorDeserialize, ','' -replace ', AnchorSerialize, AnchorDeserialize','' -replace ', InitSpace',''
@($head) + $constants[49..51] + $body + @($tail) | Set-Content -LiteralPath .\check.rs -Encoding utf8
$r = [System.Random]::new(91437)
$lines = foreach($i in 0..199) {
  $v = @(foreach ($j in 0..2) {
      if ($i -lt 8) {100000000; 100000000} elseif ($i -lt 24) {$r.Next(10,1000); $r.Next(10,1000)} else {$r.Next(1000000,900000000); $r.Next(1000000,900000000)}
      $r.Next(0,10000); $r.Next(0,10000)
  })
  $gross = if ($i -lt 8) {@(0,1,99,100,201,1000000,10000000,50000000)[$i]} elseif ($i -lt 24) {$r.Next(1,999)} else {$r.Next(100,450000000)}
  foreach($m in 0..2){ foreach ($d in 0..1){ ($v + @($m,$d,$gross)) -join ' ' } }
}
}
$lines | Set-Content -LiteralPath .\cases.txt -Encoding ascii
Set-Content -LiteralPath .\check.lean -Value ($model + "`n" + $runner) -Encoding utf8
rustc --edition=2021 .\check.rs -o .\check.exe
if ($LASTEXITCODE -ne 0) { throw 'Rust build failed' }
$rust = & .\check.exe
if ($LASTEXITCODE -ne 0) { throw 'Rust execution failed' }
$lean = lean --run .\check.lean
if ($LASTEXITCODE -ne 0) { throw 'Lean execution failed' }
if ($rust.Count -ne $expected -or $lean.Count -ne $rust.Count) {throw 'Unexpected result count'}
for ($i = 0; $i -lt $rust.Count; $i++) {
  if ($rust[$i] -cne $lean[$i] -or ($rust[$i] -split ' ').Count -ne $columns) {
    throw "Case $i at $($lines[$i]) gave Rust $($rust[$i]) and Lean $($lean[$i])"
  }
}
Write-Output "All $($rust.Count) cases matched across $columns fields per case."
} finally {
  Pop-Location
  foreach ($name in @('check.rs','check.exe','check.pdb','check.lean','cases.txt')) {
    $path = Join-Path $scratch $name
    if (Test-Path -LiteralPath $path) { Remove-Item -LiteralPath $path -Force }
  }
  if ((Get-ChildItem -Force -LiteralPath $scratch).Count -eq 0) { Remove-Item -LiteralPath $scratch }
}
