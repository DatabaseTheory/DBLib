// GitHub Pages serves extensionless paths. Keep real filenames for local files
// and previews served by ordinary static HTTP servers.
const onPages = location.origin === 'https://databasetheory.github.io' &&
  location.pathname.startsWith('/DBLib/');
function pagePath(name) {
  if (!onPages) return name + '.html';
  return name === 'index' ? './' : name;
}

if (onPages) {
  const page = location.pathname.match(/^\/DBLib\/([\w-]+)\.html$/);
  if (page) {
    history.replaceState(history.state, '', pagePath(page[1]) + location.search + location.hash);
  }
  // Only rewrite relative page links. External profiles may also end in .html.
  for (const link of document.querySelectorAll('a[href]')) {
    const target = link.getAttribute('href').match(/^([\w-]+)\.html([?#].*)?$/);
    if (target) link.setAttribute('href', pagePath(target[1]) + (target[2] || ''));
  }
}

// Keep bookmarks from the single-page prototype working at the site root.
if (document.body.classList.contains('home')) {
  function followBookmark() {
    const route = location.hash.match(/^#(about|library|manifesto|people|news|contribute)(?:\/([\w-]+))?$/);
    if (!route) return;
    const page = route[1] === 'library' ? 'about' : route[1];
    location.replace(pagePath(page) + location.search + (route[2] ? '#' + route[2] : ''));
  }
  followBookmark();
  window.addEventListener('hashchange', followBookmark);
}

const menu = document.getElementById('menu');
const navigation = document.getElementById('navigation');
function closeMenu() {
  navigation.classList.remove('open');
  menu.setAttribute('aria-expanded', 'false');
}
menu.onclick = () => menu.setAttribute('aria-expanded', String(navigation.classList.toggle('open')));
document.addEventListener('keydown', event => {
  if (event.key === 'Escape' && navigation.classList.contains('open')) {
    closeMenu();
    menu.focus();
  }
});
document.addEventListener('click', event => {
  if (!menu.contains(event.target)) closeMenu();
});
window.addEventListener('pageshow', closeMenu);

const contents = document.querySelector('.contents');
if (contents) {
  const toggle = contents.querySelector('button');
  const links = [...contents.querySelectorAll('a')];
  const sections = [...document.querySelectorAll('.paper-text h2')];
  toggle.onclick = () => toggle.setAttribute('aria-expanded',
    String(toggle.getAttribute('aria-expanded') !== 'true'));
  for (const link of links) {
    link.onclick = () => toggle.setAttribute('aria-expanded', 'false');
  }
  function highlightSection() {
    const current = sections.findLastIndex(h => h.getBoundingClientRect().top <= 115);
    links.forEach((link, i) => {
      if (i === Math.max(current, 0)) link.setAttribute('aria-current', 'location');
      else link.removeAttribute('aria-current');
    });
  }
  window.addEventListener('scroll', highlightSection, {passive:true});
  window.addEventListener('pageshow', highlightSection);
  window.addEventListener('hashchange', highlightSection);
  highlightSection();

  // Local files open directly in browsers that ignore the download attribute.
  const pdf = document.querySelector('.download');
  if (pdf.protocol === 'file:') {
    pdf.removeAttribute('download');
    pdf.querySelector('path').setAttribute('d', 'M5 19 19 5M6 5h13v13');
    pdf.querySelector('span').textContent = 'Open PDF';
  }
}

// Without JavaScript, leave the navigation and contents links expanded.
document.documentElement.classList.add('interactive');
