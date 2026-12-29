// TK-2475. Independent check of the cover of symmetric A in order 14.
// Usage: ./clases build/signos14.txt. A sign change acts on rows AND columns.
#include <algorithm>
#include <array>
#include <bitset>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr int N = 14;
using Row = array<int, N>;
using Mat = array<Row, N>;
void require(bool ok) {
  if (!ok)
    throw runtime_error("invalid certificate");
}
struct Iso {
  Mat const &a, &b;
  int n, eps;
  Row p{}, s{};
  int used = 0;
  vector<pair<Row, Row>> maps;
  // Find a(i,j) = eps s(i)s(j) b(p(i),p(j)).
  bool go(int at, bool all) {
    if (at == n) {
      maps.emplace_back(p, s);
      return !all;
    }
    int i = -1, best = -1;
    for (int u = 0; u < n; u++)
      if (!s[u]) {
        int r = 0;
        for (int v = 0; v < n; v++)
          r += (s[v] && a[u][v]);
        if (r > best)
          best = r, i = u;
      }
    for (int j = 0; j < n; j++)
      if (!(used >> j & 1) && a[i][i] == eps * b[j][j]) {
        for (int d : {1, -1}) {
          // Global negation leaves the switching unchanged.
          if (d < 0 && (!at || (!all && !best)))
            continue;
          bool ok = true;
          for (int k = 0; k < n; k++)
            if (s[k] && a[i][k] != eps * d * s[k] * b[j][p[k]]) {
              ok = false;
              break;
            }
          if (!ok)
            continue;
          s[i] = d;
          p[i] = j;
          used |= 1 << j;
          if (go(at + 1, all))
            return true;
          s[i] = 0;
          used ^= 1 << j;
        }
      }
    return false;
  }
};
vector<pair<int, Mat>> blocks;
long leaves = 0;
Mat a{};
void grow(int i, int disc) {
  if (i == disc) {
    leaves++;
    for (auto &[n, b] : blocks)
      if (i == n && Iso{a, b, n, 1}.go(0, false))
        return;
    blocks.emplace_back(i, a);
    return;
  }
  Row &r = a[i];
  int need = 4;
  for (int j = 0; j < i; j++)
    need -= abs(r[j] = a[j][i]);
  if (need < 0)
    return;
  // Previously unseen neighbours can be consecutive and get a positive edge.
  auto fillrow = [&](auto &self, int j, int left) -> void {
    if (j == disc || !left) {
      if (disc + left > N)
        return;
      for (int k = disc; k < disc + left; k++)
        r[k] = 1;
      bool ok = true;
      for (int u = 0; u < i; u++) {
        int d = 0;
        for (int k = 0; k < disc; k++)
          d += r[k] * a[u][k];
        if (d) {
          ok = false;
          break;
        }
      }
      if (ok)
        grow(i + 1, disc + left);
      for (int k = disc; k < disc + left; k++)
        r[k] = 0;
      return;
    }
    self(self, j + 1, left);
    for (int d : {1, -1}) {
      r[j] = d;
      self(self, j + 1, left - 1);
    }
    r[j] = 0;
  };
  fillrow(fillrow, i, need);
  r.fill(0);
}
// Necessary linear parity conditions for the signs on D, over F_2.
bool parity(Mat const &a) {
  using Bits = bitset<197>;
  array<Bits, 196> piv{};
  for (int i = 0; i < N; i++)
    for (int j = 0; j < i; j++) {
      Bits row;
      int common = 0;
      for (int k = 0; k < N; k++)
        if (!a[i][k] && !a[j][k]) {
          row.flip(min(i, k) * N + max(i, k));
          row.flip(min(j, k) * N + max(j, k));
          common++;
        }
      if (common % 2)
        return false;
      row[196] = (common / 2) % 2;
      for (int k = 0; k < 196; k++)
        if (row[k]) {
          if (piv[k][k])
            row ^= piv[k];
          else {
            piv[k] = row;
            break;
          }
        }
      if (row.count() == 1 && row[196])
        return false;
    }
  return true;
}
vector<Mat> passed;
long total = 0;
void join(int off, int first) {
  if (off == N) {
    total++;
    if (parity(a))
      passed.push_back(a);
    return;
  }
  for (int k = first; k < (int)blocks.size(); k++) {
    auto &[n, b] = blocks[k];
    if (off + n > N)
      continue;
    for (int i = 0; i < n; i++)
      for (int j = 0; j < n; j++)
        a[off + i][off + j] = b[i][j];
    join(off + n, k);
    for (int i = 0; i < n; i++)
      for (int j = 0; j < n; j++)
        a[off + i][off + j] = 0;
  }
}
int main(int argc, char **argv) {
  require(argc == 2);
  grow(0, 1);
  a = {};
  join(0, 0);
  cout << "leaves " << leaves << " connected " << blocks.size() << " total "
       << total << " parity " << passed.size() << endl;
  require(total == 68 && passed.size() == 16);
  map<int, Mat> bases;
  map<int, vector<int>> signs;
  ifstream in(argv[1]);
  int id, r, rows = 0;
  while (in >> id >> r) {
    require(r >= 0 && r < (1 << N));
    Mat m{};
    for (int i = 0; i < N; i++)
      for (int j = 0; j < N; j++) {
        int x;
        require(bool(in >> x) && x >= -1 && x <= 1);
        m[i][j] = (((r >> i) ^ (r >> j)) & 1) ? -x : x;
      }
    if (!bases.count(id))
      bases[id] = m;
    require(bases.at(id) == m);
    signs[id].push_back(r);
    rows++;
  }
  require(in.eof() && rows == 1198 && bases.size() == 12);
  for (auto &m : passed) {
    bool ok = false;
    for (auto &[id, b] : bases)
      for (int e : {1, -1})
        if (Iso{m, b, N, e}.go(0, false))
          ok = true;
    require(ok);
  }
  for (auto &[id, b] : bases) {
    require(any_of(passed.begin(), passed.end(), [&](Mat const &m) {
      return Iso{m, b, N, 1}.go(0, false) || Iso{m, b, N, -1}.go(0, false);
    }));
    bitset<1 << N> seen;
    for (int e : {1, -1}) {
      Iso g{b, b, N, e};
      g.go(0, true);
      for (auto &[p, s] : g.maps)
        for (int x : signs.at(id)) {
          int y = 0;
          for (int i = 0; i < N; i++)
            y |= (((x >> p[i]) & 1) ^ (s[i] < 0)) << i;
          seen.set(y);
          seen.set(y ^ ((1 << N) - 1));
        }
    }
    cout << "base " << id << " listed " << signs.at(id).size() << " covered "
         << seen.count() << endl;
    require(seen.all());
  }
  cout << "All 1198 orientations verified as a cover." << endl;
}
